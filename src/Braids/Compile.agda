{-
Compiling braid programs, with proofs.

Three tools:

    clean w          cancels each letter that meets its inverse.  PROVED: the
                     result is the same braid, for every program.

    sameBraid n v w  says whether v and w are the same braid, by combing both
                     (Braids.CombWords) and comparing the pieces.  PROVED: when it
                     says true, they are the same braid.  Not proved: that it
                     always says true when they are; we have not shown that the
                     combed pieces are unique as words.  (Braids.ArtinFaithful
                     proves that equality of braids is decidable; this test is
                     the one that runs fast.)

    shorten w        a shorter program for the same Fibonacci gate.  It merges
                     runs of one swap and uses that ten equal swaps do nothing to
                     the qubit.  The compiler itself is not proved; instead each
                     result is checked: Agda runs both programs exactly and
                     compares the matrices, and that gives a proof.
-}
module Braids.Compile where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool ; true ; false ; false≢true ; true≢false)
open import Cubical.Data.Empty as ⊥ using ()
open import Cubical.Data.List using (List ; [] ; _∷_ ; _++_ ; foldr ; length)
open import Cubical.Data.Nat using (ℕ ; zero ; suc ; _+_)
open import Cubical.Data.Sigma
open import Cubical.Data.SumFin using (Fin ; fzero ; fsuc)

open import Braids.BraidGroup
open import Braids.Programs
open import Braids.Words
open import Braids.CombWords
open import Braids.Combing using (push ; add ; slide)
open import Braids.Fibonacci using (same-by-running ; matrix)

private variable
  n : ℕ

-- ---------------------------------------------------------------------------
-- Booleans
-- ---------------------------------------------------------------------------

private
  _and_ : Bool → Bool → Bool
  true and b = b
  false and _ = false

  and-l : (a b : Bool) → (a and b) ≡ true → a ≡ true
  and-l true _ _ = refl
  and-l false _ p = ⊥.rec (false≢true p)

  and-r : (a b : Bool) → (a and b) ≡ true → b ≡ true
  and-r true _ p = p
  and-r false _ p = ⊥.rec (false≢true p)

  _=ᵇ_ : Bool → Bool → Bool
  true =ᵇ true = true
  false =ᵇ false = true
  _ =ᵇ _ = false

  =ᵇ-true : (a b : Bool) → (a =ᵇ b) ≡ true → a ≡ b
  =ᵇ-true true true _ = refl
  =ᵇ-true false false _ = refl
  =ᵇ-true true false p = ⊥.rec (false≢true p)
  =ᵇ-true false true p = ⊥.rec (false≢true p)

-- ---------------------------------------------------------------------------
-- Cancelling
-- ---------------------------------------------------------------------------

clean : Program n → Program n
clean = foldr consP []

clean-ok : (w : Program n) → ⟦ clean w ⟧ ≡ ⟦ w ⟧
clean-ok [] = refl
clean-ok (l ∷ w) = consP-ok l (clean w) ∙ cong (letter l ∙_) (clean-ok w)

-- ---------------------------------------------------------------------------
-- Same braid?
-- ---------------------------------------------------------------------------

sameWord : {m : ℕ} → Word m → Word m → Bool
sameWord [] [] = true
sameWord ((b , i) ∷ u) ((c , j) ∷ v) = (b =ᵇ c) and ((i =ᶠ j) and sameWord u v)
sameWord _ _ = false

sameWord-ok : {m : ℕ} (u v : Word m) → sameWord u v ≡ true → u ≡ v
sameWord-ok [] [] _ = refl
sameWord-ok ((b , i) ∷ u) ((c , j) ∷ v) p = cong₂ _∷_
  (≡-× (=ᵇ-true b c (and-l (b =ᵇ c) _ p)) (=ᶠ-true i j (and-l (i =ᶠ j) _ p₂)))
  (sameWord-ok u v (and-r (i =ᶠ j) _ p₂))
  where p₂ = and-r (b =ᵇ c) _ p
sameWord-ok [] (_ ∷ _) p = ⊥.rec (false≢true p)
sameWord-ok (_ ∷ _) [] p = ⊥.rec (false≢true p)

private
  -- On one strand every program is empty.
  one-strand : (v : Program 0) → ⟦ v ⟧ ≡ refl
  one-strand [] = refl
  one-strand (over () ∷ _)
  one-strand (under () ∷ _)

sameBraid : (n : ℕ) → Program n → Program n → Bool
sameBraid zero _ _ = true
sameBraid (suc n) v w = same (combW v) (combW w)
  where
  same : Combing n → Combing n → Bool
  same (combing f c k) (combing g d l) =
    sameWord f g and ((k =ᶠ l) and sameBraid n c d)

-- THEOREM.  When sameBraid says true, the two programs are the same braid.
sameBraid-ok : (n : ℕ) (v w : Program n) → sameBraid n v w ≡ true → ⟦ v ⟧ ≡ ⟦ w ⟧
sameBraid-ok zero v w _ = one-strand v ∙ sym (one-strand w)
sameBraid-ok (suc n) v w p =
  combW-ok v ∙ same-ok (combW v) (combW w) p ∙ sym (combW-ok w)
  where
  same-ok : (S T : Combing n)
    → sameWord (loop S) (loop T) and ((end S =ᶠ end T) and sameBraid n (others S) (others T)) ≡ true
    → meaning S ≡ meaning T
  same-ok (combing f c k) (combing g d l) q =
    cong₂ (λ u e → (push ⟪ u ⟫ ∙ add e) ∙ slide (suc n) k)
      (sameWord-ok f g (and-l (sameWord f g) _ q)) (sameBraid-ok n c d (and-r (k =ᶠ l) _ q₂))
    ∙ cong (λ j → (push ⟪ g ⟫ ∙ add ⟦ d ⟧) ∙ slide (suc n) j) (=ᶠ-true k l (and-l (k =ᶠ l) _ q₂))
    where q₂ = and-r (sameWord f g) _ q

-- ---------------------------------------------------------------------------
-- Shorter programs for the same Fibonacci gate
-- ---------------------------------------------------------------------------

{-
A run is a swap i done e times, with e counted mod 10, since ten equal swaps do
nothing to the qubit.  It is written with the fewest letters: e swaps over for
e ≤ 5, and 10 - e swaps under otherwise.

The runs are kept on a stack, last run first.  A new run on the same swap as the
top merges with it, and a run that comes to 0 disappears, so the run under it can
merge with the next one.
-}
private
  _mod10 : ℕ → ℕ
  n mod10 = go n
    where
    go : ℕ → ℕ
    go (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc k)))))))))) = go k
    go k = k

  isZero : ℕ → Bool
  isZero zero = true
  isZero (suc _) = false

  Run = Fin 2 × ℕ

  pushRun : Run → List Run → List Run
  pushRun (i , e) [] = if isZero e then [] else ((i , e) ∷ [])
    where
    if_then_else_ : Bool → List Run → List Run → List Run
    if true then a else _ = a
    if false then _ else b = b
  pushRun (i , e) ((j , f) ∷ rest) = merge (i =ᶠ j)
    where
    merge : Bool → List Run
    merge true with (e + f) mod10
    ... | zero = rest
    ... | g = (i , g) ∷ rest
    merge false = (i , e) ∷ (j , f) ∷ rest

  toRun : Letter 2 → Run
  toRun (over i) = i , 1
  toRun (under i) = i , 9

  runs : Program 2 → List Run → List Run
  runs [] stack = stack
  runs (l ∷ w) stack = runs w (pushRun (toRun l) stack)

  times : ℕ → Letter 2 → Program 2
  times zero _ = []
  times (suc k) l = l ∷ times k l

  expand : Run → Program 2
  expand (i , 6) = times 4 (under i)
  expand (i , 7) = times 3 (under i)
  expand (i , 8) = times 2 (under i)
  expand (i , 9) = times 1 (under i)
  expand (i , e) = times e (over i)

  unstack : List Run → Program 2 → Program 2
  unstack [] w = w
  unstack (r ∷ rs) w = unstack rs (expand r ++ w)

shorten : Program 2 → Program 2
shorten w = unstack (runs w []) []

-- ---------------------------------------------------------------------------
-- Examples
-- ---------------------------------------------------------------------------

private
  a b a⁻¹ b⁻¹ : Letter 2
  a = over fzero
  b = over (fsuc fzero)
  a⁻¹ = under fzero
  b⁻¹ = under (fsuc fzero)

  rep : {A : Type} → ℕ → List A → List A
  rep zero w = []
  rep (suc k) w = w ++ rep k w

-- Same braid, by combing.
braid-relation : ⟦ a ∷ b ∷ a ∷ [] ⟧ ≡ ⟦ b ∷ a ∷ b ∷ [] ⟧
braid-relation = sameBraid-ok 2 (a ∷ b ∷ a ∷ []) (b ∷ a ∷ b ∷ []) refl

-- The full twist on three strands two ways:  (σ₀σ₁)³ = (σ₁σ₀)³ = (σ₀σ₁σ₀)².
full-twist : ⟦ rep 3 (a ∷ b ∷ []) ⟧ ≡ ⟦ rep 3 (b ∷ a ∷ []) ⟧
full-twist = sameBraid-ok 2 (rep 3 (a ∷ b ∷ [])) (rep 3 (b ∷ a ∷ [])) refl

full-twist' : ⟦ rep 3 (a ∷ b ∷ []) ⟧ ≡ ⟦ rep 2 (a ∷ b ∷ a ∷ []) ⟧
full-twist' = sameBraid-ok 2 (rep 3 (a ∷ b ∷ [])) (rep 2 (a ∷ b ∷ a ∷ [])) refl

-- The full twist commutes with every braid; here with σ₀.
twist-central : ⟦ a ∷ rep 3 (a ∷ b ∷ []) ⟧ ≡ ⟦ rep 3 (a ∷ b ∷ []) ++ a ∷ [] ⟧
twist-central = sameBraid-ok 2 (a ∷ rep 3 (a ∷ b ∷ [])) (rep 3 (a ∷ b ∷ []) ++ a ∷ []) refl

-- σ₀σ₁σ₀⁻¹ and σ₁ are different braids: they move the strands differently.  The
-- test says false.  (A false answer is not a proof by itself.)
not-the-same : sameBraid 2 (a ∷ b ∷ a⁻¹ ∷ []) (b ∷ []) ≡ false
not-the-same = refl

-- Shortening.  (σ₀⁶ σ₁⁻⁷)³ has 39 letters; the result has 21:  (σ₀⁻⁴ σ₁³)³.
long short : Program 2
long = rep 3 (rep 6 (a ∷ []) ++ rep 7 (b⁻¹ ∷ []))
short = shorten long

short-is : short ≡ rep 3 (rep 4 (a⁻¹ ∷ []) ++ rep 3 (b ∷ []))
short-is = refl

length-long : length long ≡ 39
length-long = refl

length-short : length short ≡ 21
length-short = refl

-- The certificate: Agda runs both programs exactly and compares the gates.
short-ok : matrix ⟦ short ⟧ ≡ matrix ⟦ long ⟧
short-ok = same-by-running short long refl

-- σ₀¹² is the gate σ₀², although they are different braids.
twelve-ok : matrix ⟦ shorten (rep 12 (a ∷ [])) ⟧ ≡ matrix ⟦ rep 12 (a ∷ []) ⟧
twelve-ok = same-by-running (shorten (rep 12 (a ∷ []))) (rep 12 (a ∷ [])) refl

twelve-is : shorten (rep 12 (a ∷ [])) ≡ a ∷ a ∷ []
twelve-is = refl

-- Runs that vanish let their neighbours merge:  σ₀³ σ₁¹⁰ σ₀⁷  becomes nothing.
vanish : shorten (rep 3 (a ∷ []) ++ rep 10 (b ∷ []) ++ rep 7 (a ∷ [])) ≡ []
vanish = refl

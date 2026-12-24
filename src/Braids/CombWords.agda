{-
Combing that Agda can compute.

Given a program w on n+2 strands, combW w computes

    loop     a reduced word f in x 0, ..., x n: strand 0 runs around the others
    others   a program on the other n+1 strands
    end      where strand 0 ends

with  ⟦ w ⟧ ≡ push ⟪ f ⟫ ∙ add ⟦ others ⟧ ∙ slide end  (combW-ok).  For a pure
braid end is 0, and others is a program for what drop gives (dropW-ok).

It reads the program one letter at a time, as in the proof of comb in
Braids.Combing, but on lists instead of braids:

    slide k ∙ σ i    = (push g ∙ add d) ∙ slide (swap i k)      for explicit g, d
    add c ∙ push g   = push (g ◂ c⁻¹) ∙ add c                   computed by act
-}
module Braids.CombWords where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Bool using (Bool ; true ; false ; false≢true)
open import Cubical.Data.Empty as ⊥ using ()
open import Cubical.Data.List using (List ; [] ; _∷_ ; _++_)
open import Cubical.Data.Nat using (ℕ ; zero ; suc)
open import Cubical.Data.Sigma
open import Cubical.Data.SumFin using (Fin ; fzero ; fsuc ; toℕ)
open import Cubical.Algebra.Group
open import Cubical.HITs.FreeGroup using (η ; ε ; _·_ ; inv)

open import Braids.AdjacentSwaps using (swapFun ; swap-involutive)
open import Braids.BraidGroup
open import Braids.Conjugation
open import Braids.PureBraidGroup
open import Braids.ArtinAction using (F ; shift ; _◂_ ; sym-◂ ; ◂-sym ; ◂-∙)
open import Braids.Combing
open import Braids.Programs
open import Braids.Words
open import Braids.Splitting
  using (isPure ; perm ; perm-∙ ; pure→ ; perm-slide ; perm-combed ; rest≡ ; combP ; drop ; toBraid)

private variable
  n : ℕ

private
  module C {n : ℕ} = Conj (BraidGroup n)

-- ---------------------------------------------------------------------------
-- Programs for add and push
-- ---------------------------------------------------------------------------

-- The same program, one strand further on.
raiseP : Program n → Program (suc n)
raiseP [] = []
raiseP (over i ∷ w) = over (fsuc i) ∷ raiseP w
raiseP (under i ∷ w) = under (fsuc i) ∷ raiseP w

raiseP-ok : (w : Program n) → ⟦ raiseP w ⟧ ≡ add ⟦ w ⟧
raiseP-ok [] = refl
raiseP-ok (over i ∷ w) = cong (σ (fsuc i) ∙_) (raiseP-ok w) ∙ sym (add-∙ (σ i) ⟦ w ⟧)
raiseP-ok (under i ∷ w) = cong (sym (σ (fsuc i)) ∙_) (raiseP-ok w) ∙ sym (add-∙ (sym (σ i)) ⟦ w ⟧)

-- Put two programs together, cancelling a crossing and its undoing where they meet.
cancelsL : Letter n → Letter n → Bool
cancelsL (over i) (under j) = i =ᶠ j
cancelsL (under i) (over j) = i =ᶠ j
cancelsL (over i) (over j) = false
cancelsL (under i) (under j) = false

cancelsL-ok : (l l' : Letter n) → cancelsL l l' ≡ true → letter l ∙ letter l' ≡ refl
cancelsL-ok (over i) (under j) p = cong (λ j → σ i ∙ sym (σ j)) (sym (=ᶠ-true i j p)) ∙ rCancel (σ i)
cancelsL-ok (under i) (over j) p = cong (λ j → sym (σ i) ∙ σ j) (sym (=ᶠ-true i j p)) ∙ lCancel (σ i)
cancelsL-ok (over i) (over j) p = ⊥.rec (false≢true p)
cancelsL-ok (under i) (under j) p = ⊥.rec (false≢true p)

private
  pickP : Bool → Letter n → Letter n → Program n → Program n
  pickP true l l' w = w
  pickP false l l' w = l ∷ l' ∷ w

  pickP-ok : (c : Bool) (l l' : Letter n) (w : Program n) → (c ≡ true → letter l ∙ letter l' ≡ refl)
    → ⟦ pickP c l l' w ⟧ ≡ letter l ∙ (letter l' ∙ ⟦ w ⟧)
  pickP-ok true l l' w h = lUnit _ ∙ cong (_∙ ⟦ w ⟧) (sym (h refl)) ∙ sym (assoc _ _ _)
  pickP-ok false l l' w h = refl

consP : Letter n → Program n → Program n
consP l [] = l ∷ []
consP l (l' ∷ w) = pickP (cancelsL l l') l l' w

consP-ok : (l : Letter n) (w : Program n) → ⟦ consP l w ⟧ ≡ letter l ∙ ⟦ w ⟧
consP-ok l [] = refl
consP-ok l (l' ∷ w) = pickP-ok (cancelsL l l') l l' w (cancelsL-ok l l')

infixr 5 _⊕_

_⊕_ : Program n → Program n → Program n
[] ⊕ w = w
(l ∷ v) ⊕ w = consP l (v ⊕ w)

⊕-ok : (v w : Program n) → ⟦ v ⊕ w ⟧ ≡ ⟦ v ⟧ ∙ ⟦ w ⟧
⊕-ok [] w = lUnit _
⊕-ok (l ∷ v) w = consP-ok l (v ⊕ w) ∙ cong (letter l ∙_) (⊕-ok v w) ∙ assoc _ _ _

-- Strand 0 goes once around strand j+1.
aroundP : (n : ℕ) → Fin (suc n) → Program (suc n)
aroundP n fzero = over fzero ∷ over fzero ∷ []
aroundP (suc n) (fsuc j) = under fzero ∷ (raiseP (aroundP n j) ++ (over fzero ∷ []))

aroundP-ok : (n : ℕ) (j : Fin (suc n)) → ⟦ aroundP n j ⟧ ≡ around n j
aroundP-ok n fzero = cong (σ₀ ∙_) (sym (rUnit σ₀))
aroundP-ok (suc n) (fsuc j) = cong (sym σ₀ ∙_)
    (⟦⟧-++ (raiseP (aroundP n j)) _ ∙ cong₂ _∙_ (raiseP-ok (aroundP n j) ∙ cong add (aroundP-ok n j)) (sym (rUnit σ₀)))
  ∙ assoc _ _ _

-- A program for push f.
pushProgram : Word (suc n) → Program (suc n)
pushProgram [] = []
pushProgram ((true , j) ∷ w) = aroundP _ j ⊕ pushProgram w
pushProgram ((false , j) ∷ w) = undo (aroundP _ j) ⊕ pushProgram w

pushProgram-ok : (w : Word (suc n)) → ⟦ pushProgram w ⟧ ≡ push ⟪ w ⟫
pushProgram-ok [] = refl
pushProgram-ok ((true , j) ∷ w) = ⊕-ok (aroundP _ j) _ ∙ cong₂ _∙_ (aroundP-ok _ j) (pushProgram-ok w)
pushProgram-ok ((false , j) ∷ w) = ⊕-ok (undo (aroundP _ j)) _
  ∙ cong₂ _∙_ (⟦⟧-undo (aroundP _ j) ∙ cong sym (aroundP-ok _ j)) (pushProgram-ok w)

-- A program for slide k.
slideP : (n : ℕ) → Fin (suc n) → Program n
slideP n fzero = []
slideP (suc n) (fsuc k) = under fzero ∷ raiseP (slideP n k)

slideP-ok : (n : ℕ) (k : Fin (suc n)) → ⟦ slideP n k ⟧ ≡ slide n k
slideP-ok n fzero = refl
slideP-ok (suc n) (fsuc k) = cong (sym σ₀ ∙_) (raiseP-ok (slideP n k) ∙ cong add (slideP-ok n k))

-- What the inverse of the braid of c does to a word: the letters of c undone,
-- last first.  The same as act (undo c), but without building undo c, which
-- takes time quadratic in the length of c.
actUndo : Program n → Word (suc n) → Word (suc n)
actUndo [] g = g
actUndo (l ∷ c) g = actLetter (flip l) (actUndo c g)

actUndo-ok : (c : Program n) (g : Word (suc n)) → ⟪ actUndo c g ⟫ ≡ ⟪ g ⟫ ◂ sym ⟦ c ⟧
actUndo-ok [] g = act-ok [] g
actUndo-ok (l ∷ c) g = actLetter-ok (flip l) (actUndo c g)
  ∙ cong₂ _◂_ (actUndo-ok c g) (flip-ok l)
  ∙ sym (◂-∙ ⟪ g ⟫ (sym ⟦ c ⟧) (sym (letter l)))
  ∙ cong (⟪ g ⟫ ◂_) (sym (symDistr (letter l) ⟦ c ⟧))
  where
  flip-ok : (l : Letter n) → letter (flip l) ≡ sym (letter l)
  flip-ok (over i) = refl
  flip-ok (under i) = refl

-- ---------------------------------------------------------------------------
-- One step
-- ---------------------------------------------------------------------------

-- The braid  push ⟪ g ⟫ ∙ add ⟦ d ⟧.
combed : Word (suc n) → Program n → B (suc n)
combed g d = push ⟪ g ⟫ ∙ add ⟦ d ⟧

private
  -- The pieces of  slide k ∙ σ i,  as in slide-σ of Braids.Combing.
  slideWords : (n : ℕ) → Fin (suc n) → Fin (suc (suc n)) → Word (suc n) × Program n
  slideWords n fzero fzero = (true , fzero) ∷ [] , []
  slideWords n fzero (fsuc fzero) = [] , []
  slideWords (suc n) fzero (fsuc (fsuc k)) = [] , over fzero ∷ []
  slideWords n (fsuc i) fzero = [] , over i ∷ []
  slideWords (suc n) (fsuc i) (fsuc k) = raiseWords (slideWords n i k)
    where
    raiseWords : Word (suc n) × Program n → Word (suc (suc n)) × Program (suc n)
    raiseWords (g , d) = shiftW g , raiseP d

  slideWords-ok : (n : ℕ) (i : Fin (suc n)) (k : Fin (suc (suc n)))
    → fst (slide-σ n i k) ≡ combed (fst (slideWords n i k)) (snd (slideWords n i k))
  slideWords-ok n fzero fzero = rUnit _ ∙ rUnit _
  slideWords-ok n fzero (fsuc fzero) = rUnit refl
  slideWords-ok (suc n) fzero (fsuc (fsuc k)) = lUnit _ ∙ cong (refl ∙_) (rUnit _ ∙ sym (add-∙ σ₀ refl))
  slideWords-ok n (fsuc i) fzero = lUnit _ ∙ cong (refl ∙_) (rUnit _ ∙ sym (add-∙ (σ i) refl))
  slideWords-ok (suc n) (fsuc i) (fsuc k) =
    cong (λ y → C.conj (sym σ₀) (add y)) (slideWords-ok n i k)
    ∙ snd (snd (combed-raise (⟪ g ⟫ , ⟦ d ⟧ , refl)))
    ∙ cong₂ (λ a b → push a ∙ add b) (sym (shiftW-ok g)) (sym (raiseP-ok d))
    where
    g = fst (slideWords n i k)
    d = snd (slideWords n i k)

  -- add b ∙ push g  =  push (g ◂ b⁻¹) ∙ add b
  past : (b : B n) (g : F (suc n)) → add b ∙ push g ≡ push (g ◂ sym b) ∙ add b
  past b g = C.conj→ (cong (λ w → C.conj (add b) (push w)) (sym (sym-◂ g b)) ∙ move b (g ◂ sym b))

  sym-combed : (g : Word (suc n)) (d : Program n) → sym (combed g d) ≡ combed (act d (invW g)) (undo d)
  sym-combed g d = symDistr (push ⟪ g ⟫) (add ⟦ d ⟧) ∙ past (sym ⟦ d ⟧) (inv ⟪ g ⟫)
    ∙ cong₂ (λ a b → push a ∙ add b)
        (sym (act-ok d (invW g) ∙ cong (_◂ ⟦ d ⟧) (invW-ok g))) (sym (⟦⟧-undo d))

  -- From  x ∙ s = h ∙ y  get  y ∙ s⁻¹ = h⁻¹ ∙ x.
  turn : {m : ℕ} {u s h y : B m} → u ∙ s ≡ h ∙ y → y ∙ sym s ≡ sym h ∙ u
  turn {u = u} {s} {h} {y} e =
    cong (_∙ sym s) (sym (C.cancel⁻ h y)) ∙ cong (λ z → (sym h ∙ z) ∙ sym s) (sym e)
    ∙ sym (assoc _ _ _) ∙ cong (sym h ∙_) (sym (assoc _ _ _) ∙ cong (u ∙_) (rCancel s) ∙ sym (rUnit u))

-- slide k ∙ letter l  =  combed g d ∙ slide k'
slideLetter : (n : ℕ) → Fin (suc (suc n)) → Letter (suc n) → Word (suc n) × Program n × Fin (suc (suc n))
slideLetter n k (over i) = withEnd (slideWords n i k) (swapFun i k)
  where
  withEnd : Word (suc n) × Program n → Fin (suc (suc n)) → Word (suc n) × Program n × Fin (suc (suc n))
  withEnd (g , d) k' = g , d , k'
slideLetter n k (under i) = inverse (slideWords n i (swapFun i k)) (swapFun i k)
  where
  inverse : Word (suc n) × Program n → Fin (suc (suc n)) → Word (suc n) × Program n × Fin (suc (suc n))
  inverse (g , d) k' = act d (invW g) , undo d , k'

slideLetter-ok : (n : ℕ) (k : Fin (suc (suc n))) (l : Letter (suc n))
  → let (g , d , k') = slideLetter n k l in slide (suc n) k ∙ letter l ≡ combed g d ∙ slide (suc n) k'
slideLetter-ok n k (over i) =
  snd (snd (slide-σ n i k)) ∙ cong (_∙ slide (suc n) (swapFun i k)) (slideWords-ok n i k)
slideLetter-ok n k (under i) =
  turn (snd (snd (slide-σ n i k')) ∙ cong₂ (λ a j → a ∙ slide (suc n) j) (slideWords-ok n i k') (swap-involutive i k))
  ∙ cong (_∙ slide (suc n) k') (sym-combed (fst (slideWords n i k')) (snd (slideWords n i k')))
  where k' = swapFun i k

-- ---------------------------------------------------------------------------
-- Combing a program
-- ---------------------------------------------------------------------------

record Combing (m : ℕ) : Type where
  constructor combing
  field
    loop   : Word (suc m)
    others : Program m
    end    : Fin (suc (suc m))

open Combing public

-- The braid that a combing stands for.
meaning : Combing n → B (suc n)
meaning {n} (combing f c k) = combed f c ∙ slide (suc n) k

-- Inside the algorithm the loop is kept after the other strands,
--
--     add ⟦ c ⟧ ∙ push ⟪ f ⟫ ∙ slide k,
--
-- because then each step acts on the loop by at most one crossing.  Acting on a
-- new piece by all of c at each step instead takes time cubic in the length.
record State (m : ℕ) : Type where
  constructor state
  field
    before : Program m
    after  : Word (suc m)
    place  : Fin (suc (suc m))

meaningS : State n → B (suc n)
meaningS {n} (state c f k) = (add ⟦ c ⟧ ∙ push ⟪ f ⟫) ∙ slide (suc n) k

private
  -- push x ∙ add b  =  add b ∙ push (x ◂ b)
  push-add : (u : F (suc n)) (b : B n) → push u ∙ add b ≡ add b ∙ push (u ◂ b)
  push-add u b = cong (λ y → push y ∙ add b) (sym (◂-sym u b)) ∙ sym (past b (u ◂ b))

stepS : State n → Letter (suc n) → State n
stepS {n} (state c f k) l = stepWith c f (slideLetter n k l)
  where
  -- The result of slideLetter is passed as one argument, so that it is computed
  -- once.  (A let would be copied to each place it is used.)
  stepWith : Program n → Word (suc n) → Word (suc n) × Program n × Fin (suc (suc n)) → State n
  stepWith c f (g , d , k') = state (c ⊕ d) (act d (f ⊙ g)) k'

stepS-ok : (S : State n) (l : Letter (suc n)) → meaningS S ∙ letter l ≡ meaningS (stepS S l)
stepS-ok {n} (state c f k) l =
  ((A ∙ Q) ∙ slide (suc n) k) ∙ letter l
    ≡⟨ sym (assoc _ _ _) ∙ cong ((A ∙ Q) ∙_) (slideLetter-ok n k l) ∙ assoc _ _ _ ⟩
  ((A ∙ Q) ∙ (push ⟪ g ⟫ ∙ add ⟦ d ⟧)) ∙ slide (suc n) k'
    ≡⟨ cong (_∙ slide (suc n) k') middle ⟩
  (add (⟦ c ⟧ ∙ ⟦ d ⟧) ∙ push ((⟪ f ⟫ · ⟪ g ⟫) ◂ ⟦ d ⟧)) ∙ slide (suc n) k'
    ≡⟨ cong₂ (λ a b → (add a ∙ push b) ∙ slide (suc n) k') (sym (⊕-ok c d))
         (sym (act-ok d (f ⊙ g) ∙ cong (_◂ ⟦ d ⟧) (⊙-ok f g))) ⟩
  meaningS (stepS (state c f k) l) ∎
  where
  A = add ⟦ c ⟧
  Q = push ⟪ f ⟫
  g = fst (slideLetter n k l)
  d = fst (snd (slideLetter n k l))
  k' = snd (snd (slideLetter n k l))
  middle : (A ∙ Q) ∙ (push ⟪ g ⟫ ∙ add ⟦ d ⟧) ≡ add (⟦ c ⟧ ∙ ⟦ d ⟧) ∙ push ((⟪ f ⟫ · ⟪ g ⟫) ◂ ⟦ d ⟧)
  middle =
    sym (assoc _ _ _) ∙ cong (A ∙_) (assoc _ _ _) ∙ cong (A ∙_) (push-add (⟪ f ⟫ · ⟪ g ⟫) ⟦ d ⟧)
    ∙ assoc _ _ _ ∙ cong (_∙ push ((⟪ f ⟫ · ⟪ g ⟫) ◂ ⟦ d ⟧)) (sym (add-∙ ⟦ c ⟧ ⟦ d ⟧))

combFrom : State n → Program (suc n) → State n
combFrom S [] = S
combFrom S (l ∷ w) = combFrom (stepS S l) w

combFrom-ok : (S : State n) (w : Program (suc n)) → meaningS S ∙ ⟦ w ⟧ ≡ meaningS (combFrom S w)
combFrom-ok S [] = sym (rUnit _)
combFrom-ok S (l ∷ w) = assoc _ _ _ ∙ cong (_∙ ⟦ w ⟧) (stepS-ok S l) ∙ combFrom-ok (stepS S l) w

-- At the end, move the loop back in front:  add c ∙ push f = push (f ◂ c⁻¹) ∙ add c.
finish : State n → Combing n
finish (state c f k) = combing (actUndo c f) c k

finish-ok : (S : State n) → meaningS S ≡ meaning (finish S)
finish-ok {n} (state c f k) = cong (_∙ slide (suc n) k)
  (past ⟦ c ⟧ ⟪ f ⟫ ∙ cong (λ y → push y ∙ add ⟦ c ⟧) (sym (actUndo-ok c f)))

-- THE ALGORITHM.
combW : Program (suc n) → Combing n
combW w = finish (combFrom (state [] [] fzero) w)

-- THEOREM.  It is correct.
combW-ok : (w : Program (suc n)) → ⟦ w ⟧ ≡ meaning (combW w)
combW-ok w = lUnit _ ∙ cong (_∙ ⟦ w ⟧) (rUnit refl ∙ rUnit _) ∙ combFrom-ok (state [] [] fzero) w
  ∙ finish-ok (combFrom (state [] [] fzero) w)

-- The pieces as one program again:  push f, then the others, then the slide.
uncomb : Combing n → Program (suc n)
uncomb {n} (combing f c k) = pushProgram f ⊕ (raiseP c ⊕ slideP (suc n) k)

uncomb-ok : (S : Combing n) → ⟦ uncomb S ⟧ ≡ meaning S
uncomb-ok {n} (combing f c k) = ⊕-ok (pushProgram f) _
  ∙ cong₂ _∙_ (pushProgram-ok f) (⊕-ok (raiseP c) _ ∙ cong₂ _∙_ (raiseP-ok c) (slideP-ok (suc n) k))
  ∙ assoc _ _ _

-- ---------------------------------------------------------------------------
-- Pure braids
-- ---------------------------------------------------------------------------

-- For a pure braid, strand 0 ends at 0.
combW-end : (w : Program (suc n)) → isPure ⟦ w ⟧ → end (combW w) ≡ fzero
combW-end {n} w h =
  sym (perm-slide (suc n) k)
  ∙ cong (perm s) (sym (perm-combed (⟪ loop S ⟫ , ⟦ others S ⟧ , refl)))
  ∙ sym (perm-∙ (combed (loop S) (others S)) s fzero)
  ∙ cong (λ b → perm b fzero) (sym (combW-ok w))
  ∙ pure→ ⟦ w ⟧ h fzero
  where
  S = combW w
  k = end S
  s = slide (suc n) k

-- THEOREM.  For a pure braid p with program w, drop p is the braid of others.
dropW-ok : (p : P (suc n)) (w : Program (suc n)) → toBraid p ≡ ⟦ w ⟧
  → toBraid (fst (drop n) p) ≡ ⟦ others (combW w) ⟧
dropW-ok {n} p w e = rest≡ (combP p) (⟪ loop S ⟫ , ⟦ others S ⟧ , e') refl
  where
  S = combW w
  pure : isPure ⟦ w ⟧
  pure = subst isPure e (permOf-forget p)
  e' : toBraid p ≡ combed (loop S) (others S)
  e' = e ∙ combW-ok w ∙ cong (λ j → combed (loop S) (others S) ∙ slide (suc n) j) (combW-end w pure)
    ∙ sym (rUnit _)

-- ---------------------------------------------------------------------------
-- Printing
-- ---------------------------------------------------------------------------

data Crossing : Type where
  over under : ℕ → Crossing

showP : Program n → List Crossing
showP [] = []
showP (over i ∷ w) = over (toℕ i) ∷ showP w
showP (under i ∷ w) = under (toℕ i) ∷ showP w

-- The word strand 0 runs along, the program of the other strands, and the place
-- where strand 0 ends.
show : Combing n → List Gen × List Crossing × ℕ
show (combing f c k) = showW f , showP c , toℕ k

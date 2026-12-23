{-
Combing: every braid is a product of three simple pieces.

    b  =  push f ∙ add b' ∙ slide k

    push f    strand 0 runs around the other strands, along the word f, and
              comes back to its place
    add b'    a braid b' of the other strands; strand 0 does not move
    slide k   strand 0 moves to place k

Only existence is proved here.  It needs nothing but the braid relations.

COUNTING.  A braid in B (suc n) has n+2 strands: strand 0 and n+1 others.  So f
is a word in n+1 letters and b' is in B n.
-}
module Braids.Combing where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Path using (Square→compPath)
open import Cubical.Foundations.Structure
open import Cubical.Data.Nat hiding (elim ; _·_)
open import Cubical.Data.Sigma
open import Cubical.Data.SumFin hiding (elim)
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.HITs.FreeGroup using (η ; ε ; _·_ ; inv) renaming (rec to onLetters)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁ ; ∣_∣₁ ; squash₁)

open import Braids.AdjacentSwaps
open import Braids.BraidGroup
open import Braids.Actions
open import Braids.Conjugation
open import Braids.ArtinAction hiding (conj)

private variable
  n : ℕ

private
  module C {n : ℕ} = Conj (BraidGroup n)
open C using (conj)

-- Seen from above, with the strands as points on a line:
--
--     push (η j)      > — — — — — — — — .
--                   0 < — — — — — .     |          around strand j+1 only, and
--                                 | j+1 |          back on the same side of 1, 2
--                       1     2   ' — — '
--
--     add b'        0     [ 1   2   · · ·   n+1 ]      b' acts in the box
--
--     slide k       0 — — — — — — — > k                1, ..., k move back by one

-- ---------------------------------------------------------------------------
-- add: one more strand, in front, that does not move
-- ---------------------------------------------------------------------------

-- The squares go to the same squares with every index raised by one.
addStrand : BB n → BB (suc n)
addStrand base = base
addStrand (σ i k) = σ (fsuc i) k
addStrand (commute i j f k l) = commute (fsuc i) (fsuc j) f k l
addStrand (pair i j a k) = pair (fsuc i) (fsuc j) a k
addStrand (pair-fill i j a k l) = pair-fill (fsuc i) (fsuc j) a k l
addStrand (braid i j a k l) = braid (fsuc i) (fsuc j) a k l
addStrand (trunc x y p q r s i j k) =
  trunc _ _ _ _ (cong (cong addStrand) r) (cong (cong addStrand) s) i j k

add : B n → B (suc n)
add = cong addStrand

add-∙ : (b c : B n) → add (b ∙ c) ≡ add b ∙ add c
add-∙ = cong-∙ addStrand

addHom : (n : ℕ) → GroupHom (BraidGroup n) (BraidGroup (suc n))
addHom n = add , makeIsGroupHom add-∙

add-conj : (a b : B n) → add (conj a b) ≡ conj (add a) (add b)
add-conj a b = add-∙ (a ∙ b) (sym a) ∙ cong (_∙ sym (add a)) (add-∙ a b)

-- The first generator, and what it commutes with.
σ₀ : B (suc n)
σ₀ {n} = σ fzero

σ₁ : B (suc (suc n))
σ₁ {n} = σ (fsuc fzero)

conjHom : (a : B n) → GroupHom (BraidGroup n) (BraidGroup n)
conjHom a = conj a , makeIsGroupHom (C.conj-· a)

σ₀-far : (b : B n) → conj σ₀ (add (add b)) ≡ add (add b)
σ₀-far {n} = braidHom≡
  (compGroupHom (compGroupHom (addHom n) (addHom (suc n))) (conjHom σ₀))
  (compGroupHom (addHom n) (addHom (suc n)))
  λ i → C.→conj (Square→compPath (commute fzero (fsuc (fsuc i)) tt))

private
  -- σ₀ σ₁ σ₀ = σ₁ σ₀ σ₁
  σ-braid₀ : σ₀ {suc n} ∙ σ₁ ∙ σ₀ ≡ σ₁ ∙ σ₀ ∙ σ₁
  σ-braid₀ {n} = σ-braid {suc (suc n)} fzero (fsuc fzero) (inl refl)

  -- σ₀ and σ₁ are conjugate, in two ways.
  σ₀→σ₁ : conj (σ₀ {suc n} ∙ σ₁) σ₀ ≡ σ₁
  σ₀→σ₁ = C.→conj (sym (assoc _ _ _) ∙ σ-braid₀)

  swapConj : conj (σ₁ {n}) σ₀ ≡ conj (sym σ₀) σ₁
  swapConj = sym (C.conj⁻ (sym (C.·-conj σ₀ σ₁ σ₀) ∙ σ₀→σ₁))

  -- σ₁ σ₀⁻¹ σ₁⁻¹ = σ₀⁻¹ σ₁⁻¹ σ₀
  σ-turn : σ₁ {n} ∙ sym σ₀ ∙ sym σ₁ ≡ sym σ₀ ∙ sym σ₁ ∙ σ₀
  σ-turn =
    σ₁ ∙ sym σ₀ ∙ sym σ₁        ≡⟨ assoc _ _ _ ⟩
    conj σ₁ (sym σ₀)            ≡⟨ C.conj-inv σ₁ σ₀ ∙ cong sym swapConj ∙ sym (C.conj-inv (sym σ₀) σ₁) ⟩
    conj (sym σ₀) (sym σ₁)      ≡⟨ sym (assoc _ _ _) ⟩
    sym σ₀ ∙ sym σ₁ ∙ σ₀        ∎

-- ---------------------------------------------------------------------------
-- push: strand 0 runs around the others
-- ---------------------------------------------------------------------------

-- around j: strand 0 goes once around strand j+1.  For j = 0 this is σ₀ σ₀.
-- For j+1: exchange strands 0 and 1, go around with the new strand 0 left
-- alone, and exchange back.
around : (n : ℕ) → Fin (suc n) → B (suc n)
around n fzero = σ₀ ∙ σ₀
around (suc n) (fsuc j) = conj (sym σ₀) (add (around n j))

pushHom : (n : ℕ) → GroupHom (Free (suc n)) (BraidGroup (suc n))
pushHom n = onLetters (around n)

push : F (suc n) → B (suc n)
push {n} = fst (pushHom n)

-- Pushing around a raised word.  The equation is this square of braids:
--
--              push (shift f)
--             ∙ — — — — — — — > ∙
--             ^                 ^
--          σ₀ |                 | σ₀      σ₀ · push (shift f) = add (push f) · σ₀
--             |                 |
--             ∙ — — — — — — — > ∙
--                add (push f)
push-shift : (n : ℕ) (f : F (suc n)) → push {suc n} (shift f) ≡ conj (sym σ₀) (add (push {n} f))
push-shift n = agreeOn (compGroupHom (shiftHom (suc n)) (pushHom (suc n)))
  (compGroupHom (compGroupHom (pushHom n) (addHom (suc n))) (conjHom (sym σ₀))) λ _ → refl

private
  -- Moving the other strands by σ i changes the word by Artin's action.
  move-σ : (n : ℕ) (i : Fin n) (j : Fin (suc n))
    → conj (σ (fsuc i)) (push {n} (image n i j)) ≡ around n j
  move-σ (suc n) fzero fzero =
    -- σ₁ (A₀ A₁ A₀⁻¹) σ₁⁻¹ = A₀   where  A₀ = σ₀², A₁ = σ₀⁻¹ σ₁² σ₀
    conj σ₁ (conj (σ₀ ∙ σ₀) (conj (sym σ₀) (add (σ₀ ∙ σ₀))))
      ≡⟨ cong (conj σ₁) (C.·-conj σ₀ σ₀ _ ∙ cong (conj σ₀) (C.conj-conj⁻ σ₀ _)) ⟩
    conj σ₁ (conj σ₀ (add (σ₀ ∙ σ₀)))
      ≡⟨ cong (λ b → conj σ₁ (conj σ₀ b)) (add-∙ σ₀ σ₀) ⟩
    conj σ₁ (conj σ₀ (σ₁ ∙ σ₁))
      ≡⟨ sym (C.·-conj σ₁ σ₀ _) ⟩
    conj (σ₁ ∙ σ₀) (σ₁ ∙ σ₁)
      ≡⟨ C.conj-· (σ₁ ∙ σ₀) σ₁ σ₁ ⟩
    conj (σ₁ ∙ σ₀) σ₁ ∙ conj (σ₁ ∙ σ₀) σ₁
      ≡⟨ cong₂ _∙_ σ₁→σ₀ σ₁→σ₀ ⟩
    σ₀ ∙ σ₀ ∎
    where
    σ₁→σ₀ : conj (σ₁ ∙ σ₀) σ₁ ≡ σ₀
    σ₁→σ₀ = C.→conj (sym (assoc _ _ _) ∙ sym σ-braid₀)
  move-σ (suc n) fzero (fsuc fzero) =
    C.conj-· σ₁ σ₀ σ₀ ∙ cong₂ _∙_ swapConj swapConj
    ∙ sym (C.conj-· (sym σ₀) σ₁ σ₁) ∙ cong (conj (sym σ₀)) (sym (add-∙ σ₀ σ₀))
  move-σ (suc (suc n)) fzero (fsuc (fsuc j)) =
    -- c is far from σ₀, so  σ₁ (σ₀⁻¹ σ₁⁻¹ c σ₁ σ₀) σ₁⁻¹ = σ₀⁻¹ σ₁⁻¹ c σ₁ σ₀
    conj σ₁ (conj (sym σ₀) (add (conj (sym σ₀) c)))
      ≡⟨ cong (λ b → conj σ₁ (conj (sym σ₀) b)) (add-conj (sym σ₀) c) ⟩
    conj σ₁ (conj (sym σ₀) (conj (sym σ₁) (add c)))
      ≡⟨ three σ₁ (sym σ₀) (sym σ₁) ⟩
    conj (σ₁ ∙ sym σ₀ ∙ sym σ₁) (add c)
      ≡⟨ cong (λ b → conj b (add c)) σ-turn ⟩
    conj (sym σ₀ ∙ sym σ₁ ∙ σ₀) (add c)
      ≡⟨ sym (three (sym σ₀) (sym σ₁) σ₀) ⟩
    conj (sym σ₀) (conj (sym σ₁) (conj σ₀ (add c)))
      ≡⟨ cong (λ b → conj (sym σ₀) (conj (sym σ₁) b)) (σ₀-far (around n j)) ⟩
    conj (sym σ₀) (conj (sym σ₁) (add c))
      ≡⟨ cong (conj (sym σ₀)) (sym (add-conj (sym σ₀) c)) ⟩
    conj (sym σ₀) (add (conj (sym σ₀) c)) ∎
    where
    c = add (around n j)
    three : (a b d : B (suc (suc (suc n)))) {x : B (suc (suc (suc n)))}
      → conj a (conj b (conj d x)) ≡ conj (a ∙ b ∙ d) x
    three a b d {x} = cong (conj a) (sym (C.·-conj b d x)) ∙ sym (C.·-conj a (b ∙ d) x)
  move-σ (suc n) (fsuc i) fzero =
    C.conj-· τ σ₀ σ₀ ∙ cong₂ _∙_ far far
    where
    τ = σ (fsuc (fsuc i))
    far : conj τ σ₀ ≡ σ₀
    far = C.→conj (sym (Square→compPath (commute fzero (fsuc (fsuc i)) tt)))
  move-σ (suc n) (fsuc i) (fsuc j) =
    conj τ (push (shift (image n i j)))              ≡⟨ cong (conj τ) (push-shift n (image n i j)) ⟩
    conj τ (conj (sym σ₀) (add p))                   ≡⟨ C.conj-conj τ (sym σ₀) (add p) ⟩
    conj (conj τ (sym σ₀)) (conj τ (add p))          ≡⟨ cong (λ b → conj b (conj τ (add p))) far ⟩
    conj (sym σ₀) (conj τ (add p))                   ≡⟨ cong (conj (sym σ₀)) (sym (add-conj (σ (fsuc i)) p)) ⟩
    conj (sym σ₀) (add (conj (σ (fsuc i)) p))        ≡⟨ cong (λ b → conj (sym σ₀) (add b)) (move-σ n i j) ⟩
    conj (sym σ₀) (add (around n j))                 ∎
    where
    τ = σ (fsuc (fsuc i))
    p = push {n} (image n i j)
    far : conj τ (sym σ₀) ≡ sym σ₀
    far = C.conj-inv τ σ₀ ∙ cong sym (C.→conj (sym (Square→compPath (commute fzero (fsuc (fsuc i)) tt))))

-- Moving the other strands by any braid b changes the word by Artin's action:
--     add b · push (f ◂ b) · (add b)⁻¹  =  push f
--
--                push (f ◂ b)
--             ∙ — — — — — — — > ∙
--             ^                 ^
--       add b |                 | add b
--             |                 |
--             ∙ — — — — — — — > ∙
--                   push f
move : (b : B n) (f : F (suc n)) → conj (add b) (push {n} (f ◂ b)) ≡ push {n} f
move {n} = subgroupInduction _ (λ b → isPropΠ λ f → trunc _ _ _ _)
  (λ f → C.1-conj _ ∙ cong push (◂-1 f))
  (λ i f → cong (λ g → conj (σ (fsuc i)) (push g)) (◂-σ f i)
    ∙ agreeOn (compGroupHom (stepHom n i) (compGroupHom (pushHom n) (conjHom (σ (fsuc i)))))
        (pushHom n) (move-σ n i) f)
  (λ b c p q f →
    conj (add (b ∙ c)) (push (f ◂ (b ∙ c)))
      ≡⟨ cong₂ (λ a g → conj a (push g)) (add-∙ b c) (◂-∙ f b c) ⟩
    conj (add b ∙ add c) (push (f ◂ b ◂ c))
      ≡⟨ C.·-conj (add b) (add c) _ ∙ cong (conj (add b)) (q (f ◂ b)) ⟩
    conj (add b) (push (f ◂ b))
      ≡⟨ p f ⟩
    push f ∎)
  (λ b p f → C.conj⁻ (p (f ◂ sym b)) ∙ cong push (sym-◂ f b))

-- ---------------------------------------------------------------------------
-- The braids  push f ∙ add b  form a subgroup
-- ---------------------------------------------------------------------------

Combed : (n : ℕ) → B (suc n) → Type
Combed n h = Σ[ f ∈ F (suc n) ] Σ[ b ∈ B n ] h ≡ push {n} f ∙ add b

combed-push : (f : F (suc n)) → Combed n (push {n} f)
combed-push f = f , refl , rUnit _

combed-add : (b : B n) → Combed n (add b)
combed-add b = ε , b , lUnit _

combed-∙ : {h k : B (suc n)} → Combed n h → Combed n k → Combed n (h ∙ k)
combed-∙ {n} {h} {k} (f , b , p) (g , c , q) = f · (g ◂ sym b) , b ∙ c ,
  (h ∙ k                                       ≡⟨ cong₂ _∙_ p q ⟩
  (push f ∙ add b) ∙ (push g ∙ add c)          ≡⟨ sym (assoc _ _ _) ∙ cong (push f ∙_) (assoc _ _ _) ⟩
  push f ∙ (add b ∙ push g) ∙ add c            ≡⟨ cong (λ a → push f ∙ a ∙ add c) past ⟩
  push f ∙ (push (g ◂ sym b) ∙ add b) ∙ add c  ≡⟨ cong (push f ∙_) (sym (assoc _ _ _)) ∙ assoc _ _ _ ⟩
  (push f ∙ push (g ◂ sym b)) ∙ add b ∙ add c  ≡⟨ cong ((push f ∙ push (g ◂ sym b)) ∙_) (sym (add-∙ b c)) ⟩
  push (f · (g ◂ sym b)) ∙ add (b ∙ c)         ∎)
  where
  past : add b ∙ push g ≡ push (g ◂ sym b) ∙ add b
  past = C.conj→ (cong (λ w → conj (add b) (push w)) (sym (sym-◂ g b)) ∙ move b (g ◂ sym b))

combed-sym : {h : B (suc n)} → Combed n h → Combed n (sym h)
combed-sym {n} (f , b , p) = subst (Combed n) (sym (symDistr _ _) ∙ cong sym (sym p))
  (combed-∙ (combed-add (sym b)) (combed-push (inv f)))

-- ---------------------------------------------------------------------------
-- slide: strand 0 moves to place k
-- ---------------------------------------------------------------------------

slide : (n : ℕ) → Fin (suc n) → B n
slide n fzero = refl
slide (suc n) (fsuc k) = sym σ₀ ∙ add (slide n k)

private
  -- Exchanging the first two strands of a combed braid, below a new strand.
  combed-raise : {h : B (suc n)} → Combed n h → Combed (suc n) (conj (sym σ₀) (add h))
  combed-raise {n} {h} (f , b , p) = shift f , add b ,
    (conj (sym σ₀) (add h)                               ≡⟨ cong (λ a → conj (sym σ₀) (add a)) p ⟩
    conj (sym σ₀) (add (push f ∙ add b))                 ≡⟨ cong (conj (sym σ₀)) (add-∙ (push f) (add b)) ∙ C.conj-· _ _ _ ⟩
    conj (sym σ₀) (add (push f)) ∙ conj (sym σ₀) (add (add b))
      ≡⟨ cong₂ _∙_ (sym (push-shift n f)) (C.conj⁻ (σ₀-far b)) ⟩
    push (shift f) ∙ add (add b)                         ∎)

  -- A slide to k followed by σ i is a slide to the new place of k, up to a
  -- combed braid in front.
  slide-σ : (n : ℕ) (i : Fin (suc n)) (k : Fin (suc (suc n)))
    → Σ[ h ∈ B (suc n) ] Combed n h × (slide (suc n) k ∙ σ i ≡ h ∙ slide (suc n) (swapFun i k))
  slide-σ n fzero fzero = σ₀ ∙ σ₀ , combed-push (η fzero) ,
    (sym (lUnit σ₀) ∙ rUnit σ₀ ∙ cong (σ₀ ∙_) (sym (rCancel σ₀)) ∙ assoc _ _ _
      ∙ cong ((σ₀ ∙ σ₀) ∙_) (rUnit (sym σ₀)))
  slide-σ n fzero (fsuc fzero) = refl , combed-add refl ,
    (cong (_∙ σ₀) (sym (rUnit (sym σ₀))) ∙ lCancel σ₀ ∙ rUnit refl)
  slide-σ (suc n) fzero (fsuc (fsuc k)) = σ₁ , combed-add σ₀ ,
    ((sym σ₀ ∙ add (sym σ₀ ∙ add s)) ∙ σ₀   ≡⟨ cong (λ a → (sym σ₀ ∙ a) ∙ σ₀) (add-∙ (sym σ₀) (add s)) ⟩
    (sym σ₀ ∙ (sym σ₁ ∙ t)) ∙ σ₀            ≡⟨ sym (outer _ _ _ _) ⟩
    sym σ₀ ∙ (sym σ₁ ∙ (t ∙ σ₀))            ≡⟨ cong (λ a → sym σ₀ ∙ (sym σ₁ ∙ a)) (sym (C.conj→ (σ₀-far s))) ⟩
    sym σ₀ ∙ (sym σ₁ ∙ (σ₀ ∙ t))            ≡⟨ outer _ _ _ _ ⟩
    (sym σ₀ ∙ (sym σ₁ ∙ σ₀)) ∙ t            ≡⟨ cong (_∙ t) (sym σ-turn) ⟩
    (σ₁ ∙ (sym σ₀ ∙ sym σ₁)) ∙ t            ≡⟨ sym (outer _ _ _ _) ⟩
    σ₁ ∙ (sym σ₀ ∙ (sym σ₁ ∙ t))            ≡⟨ cong (λ a → σ₁ ∙ (sym σ₀ ∙ a)) (sym (add-∙ (sym σ₀) (add s))) ⟩
    σ₁ ∙ (sym σ₀ ∙ add (sym σ₀ ∙ add s))    ∎)
    where
    s = slide n k
    t = add (add s)
    outer : (a b c d : B (suc (suc n))) → a ∙ (b ∙ (c ∙ d)) ≡ (a ∙ (b ∙ c)) ∙ d
    outer a b c d = cong (a ∙_) (assoc b c d) ∙ assoc a (b ∙ c) d
  slide-σ n (fsuc i) fzero = σ (fsuc i) , combed-add (σ i) , (sym (lUnit _) ∙ rUnit _)
  slide-σ (suc n) (fsuc i) (fsuc k) = let (h , c , p) = slide-σ n i k in
    conj (sym σ₀) (add h) , combed-raise c ,
    ((sym σ₀ ∙ add (slide (suc n) k)) ∙ add (σ i)        ≡⟨ sym (assoc _ _ _) ∙ cong (sym σ₀ ∙_) (sym (add-∙ (slide (suc n) k) (σ i))) ⟩
    sym σ₀ ∙ add (slide (suc n) k ∙ σ i)                 ≡⟨ cong (λ a → sym σ₀ ∙ add a) p ∙ cong (sym σ₀ ∙_) (add-∙ h s) ⟩
    sym σ₀ ∙ (add h ∙ add s)                             ≡⟨ assoc _ _ _ ⟩
    (sym σ₀ ∙ add h) ∙ add s                             ≡⟨ cong ((sym σ₀ ∙ add h) ∙_) (sym (C.cancel σ₀ _)) ∙ assoc _ _ _ ⟩
    conj (sym σ₀) (add h) ∙ (sym σ₀ ∙ add s)             ∎)
    where s = slide (suc n) (swapFun i k)

-- ---------------------------------------------------------------------------
-- THEOREM.  Every braid is a combed braid followed by a slide.
-- ---------------------------------------------------------------------------

Comb : (n : ℕ) → B (suc n) → Type
Comb n b = Σ[ k ∈ Fin (suc (suc n)) ] Σ[ h ∈ B (suc n) ] Combed n h × (b ≡ h ∙ slide (suc n) k)

comb : (b : B (suc n)) → ∥ Comb n b ∥₁
comb {n} = braidInduction _ (λ _ → squash₁)
  ∣ fzero , refl , combed-add refl , rUnit refl ∣₁
  (λ i b → PT.map (forward i b))
  (λ i b → PT.map (backward i b))
  where
  forward : (i : Fin (suc n)) (b : B (suc n)) → Comb n b → Comb n (b ∙ σ i)
  forward i b (k , h , c , p) = let (h' , c' , q) = slide-σ n i k in
    swapFun i k , h ∙ h' , combed-∙ c c' ,
    (b ∙ σ i                                      ≡⟨ cong (_∙ σ i) p ∙ sym (assoc _ _ _) ⟩
    h ∙ (slide (suc n) k ∙ σ i)                   ≡⟨ cong (h ∙_) q ∙ assoc _ _ _ ⟩
    (h ∙ h') ∙ slide (suc n) (swapFun i k)        ∎)

  -- slide k' ∙ σ i = h' ∙ slide k  with  k' = swap i k,  so
  -- b ∙ σ i = h ∙ slide k  gives  b = h ∙ h'⁻¹ ∙ slide k'.
  backward : (i : Fin (suc n)) (b : B (suc n)) → Comb n (b ∙ σ i) → Comb n b
  backward i b (k , h , c , p) = let (h' , c' , q) = slide-σ n i (swapFun i k) in
    swapFun i k , h ∙ sym h' , combed-∙ c (combed-sym c') ,
    GroupTheory.·CancelR (BraidGroup (suc n)) (σ i)
      (b ∙ σ i                                    ≡⟨ p ∙ cong (h ∙_) (sym (C.cancel⁻ h' _)) ∙ assoc _ _ _ ⟩
      (h ∙ sym h') ∙ (h' ∙ slide (suc n) k)
        ≡⟨ cong (λ j → (h ∙ sym h') ∙ (h' ∙ slide (suc n) j)) (sym (swap-involutive i k)) ⟩
      (h ∙ sym h') ∙ (h' ∙ slide (suc n) (swapFun i (swapFun i k)))
        ≡⟨ cong ((h ∙ sym h') ∙_) (sym q) ∙ assoc _ _ _ ⟩
      ((h ∙ sym h') ∙ slide (suc n) (swapFun i k)) ∙ σ i ∎)

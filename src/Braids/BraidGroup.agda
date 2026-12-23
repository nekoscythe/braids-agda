{-
The braid group, as the loops of a higher inductive type.

COUNTING.  n is the number of generators, so BraidGroup n is the braid group on
n+1 strands: the textbook's B with index n+1.

ORDER OF COMPOSITION.  The product of two braids is path composition p ∙ q: p
first, then q.
-}
module Braids.BraidGroup where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Path
open import Cubical.Data.List hiding (rec ; elim)
open import Cubical.Data.Nat hiding (elim)
open import Cubical.Data.SumFin
open import Cubical.Algebra.Group
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁ ; ∣_∣₁ ; squash₁)

open import Braids.AdjacentSwaps

private variable
  n : ℕ

-- The loops at a point of a groupoid form a group.
LoopGroup : {A : Type} → isGroupoid A → A → Group ℓ-zero
LoopGroup isGroupoidA a = makeGroup {G = a ≡ a} refl _∙_ sym (isGroupoidA a a)
  assoc (λ p → sym (rUnit p)) (λ p → sym (lUnit p)) rCancel lCancel

-- ---------------------------------------------------------------------------
-- The classifying type
-- ---------------------------------------------------------------------------

-- One point, one loop σ i for each generator, and one square for each defining
-- relation.  The relations read as plain equations are σ-commute and σ-braid
-- below; use those to compare with the textbook.
--
-- The braid relation needs a product of two loops as the side of a square.  The
-- loop pair i j is that product: pair-fill makes it equal to σ i ∙ σ j (pair≡).
-- It adds nothing new.
data BB (n : ℕ) : Type where
  base      : BB n
  σ         : Fin n → base ≡ base
  commute   : ∀ i j → Far i j → Square (σ j) (σ j) (σ i) (σ i)
  pair      : ∀ i j → Adj i j → base ≡ base
  pair-fill : ∀ i j (a : Adj i j) → Square refl (σ j) (σ i) (pair i j a)
  braid     : ∀ i j (a : Adj i j) → Square (σ j) (σ i) (pair i j a) (pair i j a)
  trunc     : isGroupoid (BB n)

-- To prove a proposition for every point of BB n, prove it for base.
BB-elimProp : {P : BB n → Type} → (∀ x → isProp (P x)) → P base → ∀ x → P x
BB-elimProp {n} {P} isPropP p = go
  where
  loop : (q : base ≡ base) → PathP (λ k → P (q k)) p p
  loop q = isProp→PathP (λ k → isPropP (q k)) p p

  go : ∀ x → P x
  go base = p
  go (σ i k) = loop (σ i) k
  go (commute i j f k l) = isProp→SquareP (λ k l → isPropP (commute i j f k l))
    (loop (σ i)) (loop (σ i)) (loop (σ j)) (loop (σ j)) k l
  go (pair i j a k) = loop (pair i j a) k
  go (pair-fill i j a k l) = isProp→SquareP (λ k l → isPropP (pair-fill i j a k l))
    (loop (σ i)) (loop (pair i j a)) refl (loop (σ j)) k l
  go (braid i j a k l) = isProp→SquareP (λ k l → isPropP (braid i j a k l))
    (loop (pair i j a)) (loop (pair i j a)) (loop (σ j)) (loop (σ i)) k l
  go (trunc x y p q r s i j k) =
    isOfHLevel→isOfHLevelDep 3 (λ x → isProp→isOfHLevelSuc 2 (isPropP x))
      (go x) (go y) (cong go p) (cong go q) (cong (cong go) r) (cong (cong go) s)
      (trunc x y p q r s) i j k

BB-connected : (x : BB n) → ∥ base ≡ x ∥₁
BB-connected = BB-elimProp (λ _ → squash₁) ∣ refl ∣₁

-- ---------------------------------------------------------------------------
-- The braid group on n+1 strands
-- ---------------------------------------------------------------------------

B : ℕ → Type
B n = Path (BB n) base base

BraidGroup : ℕ → Group ℓ-zero
BraidGroup n = LoopGroup (trunc {n}) base

-- The product of a list of generators, first entry first.
braidProduct : List (Fin n) → B n
braidProduct [] = refl
braidProduct (i ∷ w) = σ i ∙ braidProduct w

-- ---------------------------------------------------------------------------
-- The defining relations as equations of braids
-- ---------------------------------------------------------------------------

-- The auxiliary loop pair i j really is the product.
pair≡ : (i j : Fin n) (a : Adj i j) → pair i j a ≡ σ i ∙ σ j
pair≡ i j a = lUnit _ ∙ sym (Square→compPath (pair-fill i j a))

private
  commute< : (i j : Fin n) → Far i j → σ i ∙ σ j ≡ σ j ∙ σ i
  commute< i j f = Square→compPath (commute i j f)

  braid< : (i j : Fin n) → Adj i j → σ i ∙ σ j ∙ σ i ≡ σ j ∙ σ i ∙ σ j
  braid< i j a =
    σ i ∙ σ j ∙ σ i     ≡⟨ assoc _ _ _ ⟩
    (σ i ∙ σ j) ∙ σ i   ≡⟨ cong (_∙ σ i) (sym (pair≡ i j a)) ⟩
    pair i j a ∙ σ i    ≡⟨ Square→compPath (braid i j a) ⟩
    σ j ∙ pair i j a    ≡⟨ cong (σ j ∙_) (pair≡ i j a) ⟩
    σ j ∙ σ i ∙ σ j     ∎

-- σᵢσⱼ = σⱼσᵢ when |i-j| ≥ 2
σ-commute : (i j : Fin n) → Distant i j → σ i ∙ σ j ≡ σ j ∙ σ i
σ-commute i j (inl p) = commute< i j (≤→Far i j p)
σ-commute i j (inr p) = sym (commute< j i (≤→Far j i p))

-- σᵢσⱼσᵢ = σⱼσᵢσⱼ when |i-j| = 1
σ-braid : (i j : Fin n) → Neighbours i j → σ i ∙ σ j ∙ σ i ≡ σ j ∙ σ i ∙ σ j
σ-braid i j (inl p) = braid< i j (≡→Adj i j p)
σ-braid i j (inr p) = sym (braid< j i (≡→Adj j i p))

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
-- relation.  Every corner is base.  A square says that going right and then up
-- equals going up and then right.
--
--             σ i                     pair i j                 pair i j
--         ∙ — — — > ∙              ∙ — — — > ∙              ∙ — — — > ∙
--         ^         ^              ^         ^              ^         ^       ^
--     σ j | commute | σ j     refl |pair-fill| σ j      σ j |  braid  | σ i  l |
--         |         |              |         |              |         |        ∙ — >
--         ∙ — — — > ∙              ∙ — — — > ∙              ∙ — — — > ∙          k
--             σ i                      σ i                   pair i j
--
--       σᵢσⱼ = σⱼσᵢ            pair i j = σᵢσⱼ         (σᵢσⱼ)σᵢ = σⱼ(σᵢσⱼ)
--
-- The braid relation has three letters on each side, but a square has only two.
-- So pair i j is a name for the product σᵢσⱼ, and pair-fill says so (pair≡).  It
-- adds nothing new.
--
-- The relations read as plain equations are σ-commute and σ-braid below; use
-- those to compare with the textbook.
data BB (n : ℕ) : Type where
  base      : BB n
  σ         : Fin n → base ≡ base
  commute   : ∀ i j → Far i j → Square (σ j) (σ j) (σ i) (σ i)
  pair      : ∀ i j → Adj i j → base ≡ base
  pair-fill : ∀ i j (a : Adj i j) → Square refl (σ j) (σ i) (pair i j a)
  braid     : ∀ i j (a : Adj i j) → Square (σ j) (σ i) (pair i j a) (pair i j a)
  trunc     : isGroupoid (BB n)

-- A family of sets over BB n is given by its value at base and by what each
-- generator does.  The relations hold for free, because all squares in a set
-- commute.
BB-elimSet : {ℓ : Level} {P : BB n → Type ℓ} → (∀ x → isSet (P x)) → (p : P base)
  → (∀ i → PathP (λ k → P (σ i k)) p p) → ∀ x → P x
BB-elimSet {n} {P = P} isSetP p h = go
  where
  -- The value on pair i j is forced: it is the missing top of this open box,
  -- which lies over the square pair-fill i j.
  --
  --           side i j
  --         p ∙ ∙ ∙ > p
  --         ^         ^         ^
  --    refl |         | h j   l |
  --         |         |         ∙ — >
  --         p — — — > p           k
  --             h i
  side : (i j : Fin n) (a : Adj i j) → PathP (λ k → P (pair i j a k)) p p
  side i j a k = comp (λ l → P (pair-fill i j a k l))
    (λ l → λ { (k = i0) → p ; (k = i1) → h j l }) (h i k)

  go : ∀ x → P x
  go base = p
  go (σ i k) = h i k
  go (commute i j f k l) = isSet→SquareP (λ k l → isSetP (commute i j f k l))
    (h j) (h j) (h i) (h i) k l
  go (pair i j a k) = side i j a k
  go (pair-fill i j a k l) = isSet→SquareP (λ k l → isSetP (pair-fill i j a k l))
    refl (h j) (h i) (side i j a) k l
  go (braid i j a k l) = isSet→SquareP (λ k l → isSetP (braid i j a k l))
    (h j) (h i) (side i j a) (side i j a) k l
  go (trunc x y p q r s i j k) =
    isOfHLevel→isOfHLevelDep 3 (λ x → isSet→isGroupoid (isSetP x))
      (go x) (go y) (cong go p) (cong go q) (cong (cong go) r) (cong (cong go) s)
      (trunc x y p q r s) i j k

-- To prove a proposition for every point of BB n, prove it for base.
BB-elimProp : {P : BB n → Type} → (∀ x → isProp (P x)) → P base → ∀ x → P x
BB-elimProp isPropP p = BB-elimSet (λ x → isProp→isSet (isPropP x)) p
  λ i → isProp→PathP (λ k → isPropP (σ i k)) p p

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

{-
The pure braid group, and the proof that it is the kernel of the permutation map.

COUNTING.  n generators, n+1 strands, so PureBraidGroup n is the pure braid group
on n+1 strands.

A point of PB n is a point of BB n with a labelling of its strands by Fin (suc n).
A loop in PB n is a braid that carries the labelling back to itself, that is, a
braid that returns every strand to its start.
-}
module Braids.PureBraidGroup where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Structure
open import Cubical.Data.Nat hiding (elim)
open import Cubical.Data.Sigma
open import Cubical.Data.SumFin
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup)
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁ ; ∣_∣₁ ; squash₁)

open import Braids.AdjacentSwaps
open import Braids.BraidGroup
open import Braids.Permutation

private variable
  n : ℕ

-- ---------------------------------------------------------------------------
-- Definitions
-- ---------------------------------------------------------------------------

PB : ℕ → Type
PB n = Σ[ x ∈ BB n ] (Fin (suc n) ≃ ⟨ strands x ⟩)

pureBase : PB n
pureBase = base , idEquiv _

private
  isSetLabelling : (x : BB n) → isSet (Fin (suc n) ≃ ⟨ strands x ⟩)
  isSetLabelling x = isOfHLevel≃ 2 isSetFin (str (strands x))

isGroupoidPB : isGroupoid (PB n)
isGroupoidPB = isOfHLevelΣ 3 trunc (λ x → isSet→isGroupoid (isSetLabelling x))

P : ℕ → Type
P n = Path (PB n) pureBase pureBase

PureBraidGroup : ℕ → Group ℓ-zero
PureBraidGroup n = LoopGroup (isGroupoidPB {n}) pureBase

-- Forget the labelling.
forget : (n : ℕ) → GroupHom (PureBraidGroup n) (BraidGroup n)
forget n = cong fst , makeIsGroupHom (cong-∙ fst)

-- ---------------------------------------------------------------------------
-- Paths in PB n, and connectedness
-- ---------------------------------------------------------------------------

-- A braid b joins the labelling e to the labelling e ∙ₑ permOf b.  A path in PB n
-- is a braid with a square of labellings over it:
--
--                  permOf b
--     strands  ∙ — — — — — — > ∙  strands
--              ^               ^
--            e |               | f        e ∙ₑ permOf b = f
--              |               |
--      labels  ∙ — — — — — — > ∙  labels
--                    id
relabel : (b : B n) (e f : Fin (suc n) ≃ Fin (suc n))
  → e ∙ₑ permOf b ≡ f → Path (PB n) (base , e) (base , f)
relabel b e f h = ΣPathP (b , equivPathP (funExt λ k → toPathP (funExt⁻ (cong equivFun h) k)))

-- PB n is connected.  For the point (base , e), take a braid with permutation e.
PB-connected : (x : PB n) → ∥ pureBase ≡ x ∥₁
PB-connected (x , e) = BB-elimProp
  {P = λ x → (e : Fin _ ≃ ⟨ strands x ⟩) → ∥ pureBase ≡ (x , e) ∥₁}
  (λ _ → isPropΠ λ _ → squash₁)
  (λ e → ∣ relabel (braidOf e) (idEquiv _) e (compEquivIdEquiv _ ∙ permOf-braidOf e) ∣₁)
  x e

-- ---------------------------------------------------------------------------
-- The pure braid group is the kernel of the permutation map
-- ---------------------------------------------------------------------------

forget-injective : (p q : P n) → fst (forget n) p ≡ fst (forget n) q → p ≡ q
forget-injective p q h = ΣSquareSet isSetLabelling {p = p} {q = refl} {r = q} {s = refl} h

-- A pure braid has trivial permutation.
permOf-forget : (p : P n) → permOf (fst (forget n) p) ≡ idEquiv _
permOf-forget p = equivEq (funExt λ k → fromPathP (λ i → equivFun (snd (p i)) k))

-- A braid with trivial permutation is pure.
makePure : (b : B n) → permOf b ≡ idEquiv _ → P n
makePure b h = relabel b (idEquiv _) (idEquiv _) (compEquivIdEquiv _ ∙ h)

-- THEOREM.  P is the kernel of B → S, as a group.
PureBraidGroup≃Ker : (n : ℕ) → GroupEquiv (PureBraidGroup n) (kerGroup (permutation n))
PureBraidGroup≃Ker n =
    isoToEquiv (iso
      (λ p → fst (forget n) p , permOf-forget p)
      (λ (b , h) → makePure b h)
      (λ (b , h) → Σ≡Prop (isPropIsInKer (permutation n)) refl)
      (λ p → forget-injective _ p refl))
  , makeIsGroupHom (λ p q → Σ≡Prop (isPropIsInKer (permutation n)) (cong-∙ fst p q))

-- The equivalence is the inclusion of P in B.
PureBraidGroup≃Ker-forget : (p : P n)
  → fst (groupEquivFun (PureBraidGroup≃Ker n) p) ≡ fst (forget n) p
PureBraidGroup≃Ker-forget p = refl

-- ---------------------------------------------------------------------------
-- Example: the square of a generator is pure
-- ---------------------------------------------------------------------------

permOf-σ² : (i : Fin n) → permOf (σ i ∙ σ i) ≡ idEquiv _
permOf-σ² i = permOf-∙ (σ i) (σ i) ∙ cong₂ _∙ₑ_ (permOf-σ i) (permOf-σ i)
  ∙ equivEq (funExt (swap-involutive i))

σ² : Fin n → P n
σ² i = makePure (σ i ∙ σ i) (permOf-σ² i)

forget-σ² : (i : Fin n) → fst (forget n) (σ² i) ≡ σ i ∙ σ i
forget-σ² i = refl

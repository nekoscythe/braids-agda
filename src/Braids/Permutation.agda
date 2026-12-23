{-
The permutation map from the braid group to the symmetric group, and the proof
that it is surjective.

COUNTING.  n generators, n+1 strands.

ORDER OF COMPOSITION.  In BraidGroup, p ∙ q does p first.  In the library's
FinSymGroup, the product of e and f is compEquiv e f, which also applies e
first.  So the permutation map is a homomorphism as it stands, with no opposite
group.  (If your textbook multiplies permutations as functions, right factor
first, its symmetric group is the opposite of FinSymGroup.)

permOf b sends k to the final position of the strand that starts at position k.
-}
module Braids.Permutation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Path
open import Cubical.Foundations.Structure
open import Cubical.Foundations.Transport
open import Cubical.Foundations.Univalence
open import Cubical.Data.List hiding (rec ; elim)
open import Cubical.Data.Nat hiding (elim)
open import Cubical.Data.Sigma
open import Cubical.Data.SumFin
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.SymmetricGroup
open import Cubical.HITs.PropositionalTruncation using (∣_∣₁)

open import Braids.AdjacentSwaps
open import Braids.BraidGroup
open import Braids.Actions

private variable
  n : ℕ

-- ---------------------------------------------------------------------------
-- The strands, as a family of sets over BB n
-- ---------------------------------------------------------------------------

-- Over base the strands are Fin (suc n), and going round σ i swaps i and i+1.
-- The squares over the relations are drawn in Braids.Actions.
strands : BB n → hSet ℓ-zero
strands {n} = actionFamily (Fin (suc n) , isSetFin) swap swap-commute swap-braid

-- ---------------------------------------------------------------------------
-- The permutation map
-- ---------------------------------------------------------------------------

permutation : (n : ℕ) → GroupHom (BraidGroup n) (FinSymGroup (suc n))
permutation n = braidAction (Fin (suc n) , isSetFin) swap swap-commute swap-braid

-- Carry a strand along b.
permOf : B n → Fin (suc n) ≃ Fin (suc n)
permOf b = substEquiv (λ x → ⟨ strands x ⟩) b

permOf-∙ : (p q : B n) → permOf (p ∙ q) ≡ permOf p ∙ₑ permOf q
permOf-∙ {n} = IsGroupHom.pres· (snd (permutation n))

-- Generator i goes to the swap of i and i+1.
permOf-σ : (i : Fin n) → permOf (σ i) ≡ swap i
permOf-σ = braidAction-σ (Fin (suc _) , isSetFin) swap swap-commute swap-braid

-- A check by computation that would fail for the other order of composition:
-- on three strands, σ₀ ∙ σ₁ takes strand 0 to 1 and then to 2, while σ₁ ∙ σ₀
-- takes strand 0 to 0 and then to 1.
_ : equivFun (permOf {2} (σ fzero ∙ σ (fsuc fzero))) fzero ≡ fsuc (fsuc fzero)
_ = refl

_ : equivFun (permOf {2} (σ (fsuc fzero) ∙ σ fzero)) fzero ≡ fsuc fzero
_ = refl

-- ---------------------------------------------------------------------------
-- Surjectivity
-- ---------------------------------------------------------------------------

permOf-braidProduct : (w : List (Fin n)) → permOf (braidProduct w) ≡ swapProduct w
permOf-braidProduct [] = equivEq (funExt transportRefl)
permOf-braidProduct (i ∷ w) =
  permOf-∙ (σ i) (braidProduct w) ∙ cong₂ _∙ₑ_ (permOf-σ i) (permOf-braidProduct w)

-- An explicit braid for each permutation.  This is only a function that chooses
-- preimages; it is not claimed to be a homomorphism.
braidOf : Fin (suc n) ≃ Fin (suc n) → B n
braidOf e = braidProduct (fst (adjacentSwapsGenerate e))

permOf-braidOf : (e : Fin (suc n) ≃ Fin (suc n)) → permOf (braidOf e) ≡ e
permOf-braidOf e = permOf-braidProduct (fst g) ∙ snd g
  where g = adjacentSwapsGenerate e

permutation-surjective : (n : ℕ) → isSurjective (permutation n)
permutation-surjective n e = ∣ braidOf e , permOf-braidOf e ∣₁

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

private variable
  n : ℕ

-- ---------------------------------------------------------------------------
-- The strands, as a family of sets over BB n
-- ---------------------------------------------------------------------------

private
  -- Two ways round a square of equivalences agree, so their paths do.
  uaSquare : {A B C D : Type} (p : A ≃ B) (s : B ≃ D) (r : A ≃ C) (q : C ≃ D)
    → (∀ x → equivFun s (equivFun p x) ≡ equivFun q (equivFun r x))
    → Square (ua r) (ua s) (ua p) (ua q)
  uaSquare p s r q h = compPath→Square
    (sym (uaCompEquiv p s) ∙∙ cong ua (equivEq (funExt h)) ∙∙ uaCompEquiv r q)

  uaTriangle : {A B C : Type} (p : A ≃ B) (s : B ≃ C)
    → Square refl (ua s) (ua p) (ua (p ∙ₑ s))
  uaTriangle p s = compPath→Square (sym (uaCompEquiv p s) ∙ lUnit _)

  strandSet : ℕ → hSet ℓ-zero
  strandSet n = Fin (suc n) , isSetFin

  strandPath : Fin (suc n) ≃ Fin (suc n) → strandSet n ≡ strandSet n
  strandPath e = TypeOfHLevel≡ 2 (ua e)

  -- A square of sets is a square of the underlying types.
  hSetSquare : {A B C D : hSet ℓ-zero} {p : A ≡ B} {q : B ≡ D} {r : C ≡ D} {s : A ≡ C}
    → Square (cong fst p) (cong fst r) (cong fst s) (cong fst q)
    → Square p r s q
  hSetSquare = ΣSquareSet (λ _ → isProp→isSet isPropIsSet)

-- Over base the strands are Fin (suc n), and going round σ i swaps i and i+1.
strands : BB n → hSet ℓ-zero
strands {n} base = strandSet n
strands (σ i k) = strandPath (swap i) k
strands (commute i j f k l) = hSetSquare
  {p = strandPath (swap j)} {q = strandPath (swap i)}
  {r = strandPath (swap j)} {s = strandPath (swap i)}
  (uaSquare (swap i) (swap j) (swap j) (swap i) (swap-commute i j f)) k l
strands (pair i j a k) = strandPath (swap i ∙ₑ swap j) k
strands (pair-fill i j a k l) = hSetSquare
  {p = refl} {q = strandPath (swap i ∙ₑ swap j)}
  {r = strandPath (swap j)} {s = strandPath (swap i)}
  (uaTriangle (swap i) (swap j)) k l
strands (braid i j a k l) = hSetSquare
  {p = strandPath (swap j)} {q = strandPath (swap i ∙ₑ swap j)}
  {r = strandPath (swap i)} {s = strandPath (swap i ∙ₑ swap j)}
  (uaSquare (swap i ∙ₑ swap j) (swap i) (swap j) (swap i ∙ₑ swap j) (swap-braid i j a)) k l
strands (trunc x y p q r s i j k) =
  isGroupoidHSet _ _ _ _ (cong (cong strands) r) (cong (cong strands) s) i j k

-- ---------------------------------------------------------------------------
-- The permutation map
-- ---------------------------------------------------------------------------

permOf : B n → Fin (suc n) ≃ Fin (suc n)
permOf b = substEquiv (λ x → ⟨ strands x ⟩) b

permOf-∙ : (p q : B n) → permOf (p ∙ q) ≡ permOf p ∙ₑ permOf q
permOf-∙ p q = equivEq (funExt (substComposite (λ x → ⟨ strands x ⟩) p q))

permutation : (n : ℕ) → GroupHom (BraidGroup n) (FinSymGroup (suc n))
permutation n = permOf , makeIsGroupHom permOf-∙

-- Generator i goes to the swap of i and i+1.
permOf-σ : (i : Fin n) → permOf (σ i) ≡ swap i
permOf-σ i = equivEq (funExt (uaβ (swap i)))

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

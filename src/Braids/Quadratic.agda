{-
Adding a root of a quadratic equation to a ring.

For a commutative ring R and p, q in R, the elements of R[z] with z² = p z + q
are pairs (a , b), read as a + b z.  The other root of the equation is p - z, and
swapping the two roots is the map  conj.  The product of x and conj x has no z in
it; its value in R is  norm x.
-}
module Braids.Quadratic where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure
open import Cubical.Data.Sigma
open import Cubical.Algebra.CommRing
open import Cubical.Tactics.CommRingSolver

module Quadratic (R : CommRing ℓ-zero) (p q : ⟨ R ⟩) where
  open CommRingStr (snd R)

  Carrier : Type
  Carrier = ⟨ R ⟩ × ⟨ R ⟩

  infixl 6 _⊕_
  infixl 7 _⊗_

  _⊕_ _⊗_ : Carrier → Carrier → Carrier
  (a , b) ⊕ (c , d) = a + c , b + d
  (a , b) ⊗ (c , d) = a · c + q · (b · d) , a · d + b · c + p · (b · d)

  ⊖_ conj : Carrier → Carrier
  ⊖ (a , b) = - a , - b
  conj (a , b) = a + p · b , - b

  private
    assoc₁ : ∀ a b c d e f
      → a · (c · e + q · (d · f)) + q · (b · (c · f + d · e + p · (d · f)))
      ≡ (a · c + q · (b · d)) · e + q · ((a · d + b · c + p · (b · d)) · f)
    assoc₁ a b c d e f = solve! R

    assoc₂ : ∀ a b c d e f
      → a · (c · f + d · e + p · (d · f)) + b · (c · e + q · (d · f)) + p · (b · (c · f + d · e + p · (d · f)))
      ≡ (a · c + q · (b · d)) · f + (a · d + b · c + p · (b · d)) · e + p · ((a · d + b · c + p · (b · d)) · f)
    assoc₂ a b c d e f = solve! R

    one₁ : ∀ a b → a · 1r + q · (b · 0r) ≡ a
    one₁ a b = solve! R

    one₂ : ∀ a b → a · 0r + b · 1r + p · (b · 0r) ≡ b
    one₂ a b = solve! R

    dist₁ : ∀ a b c d e f
      → a · (c + e) + q · (b · (d + f)) ≡ (a · c + q · (b · d)) + (a · e + q · (b · f))
    dist₁ a b c d e f = solve! R

    dist₂ : ∀ a b c d e f
      → a · (d + f) + b · (c + e) + p · (b · (d + f))
      ≡ (a · d + b · c + p · (b · d)) + (a · f + b · e + p · (b · f))
    dist₂ a b c d e f = solve! R

    comm₁ : ∀ a b c d → a · c + q · (b · d) ≡ c · a + q · (d · b)
    comm₁ a b c d = solve! R

    comm₂ : ∀ a b c d → a · d + b · c + p · (b · d) ≡ c · b + d · a + p · (d · b)
    comm₂ a b c d = solve! R

  -- The proof of the ring laws is hidden, so that Agda never unfolds it.
  abstract
    ring-laws : IsCommRing (0r , 0r) (1r , 0r) _⊕_ _⊗_ ⊖_
    ring-laws = makeIsCommRing
      (isSet× is-set is-set)
      (λ (a , b) (c , d) (e , f) → ≡-× (+Assoc a c e) (+Assoc b d f))
      (λ (a , b) → ≡-× (+IdR a) (+IdR b))
      (λ (a , b) → ≡-× (+InvR a) (+InvR b))
      (λ (a , b) (c , d) → ≡-× (+Comm a c) (+Comm b d))
      (λ (a , b) (c , d) (e , f) → ≡-× (assoc₁ a b c d e f) (assoc₂ a b c d e f))
      (λ (a , b) → ≡-× (one₁ a b) (one₂ a b))
      (λ (a , b) (c , d) (e , f) → ≡-× (dist₁ a b c d e f) (dist₂ a b c d e f))
      (λ (a , b) (c , d) → ≡-× (comm₁ a b c d) (comm₂ a b c d))

  ring : CommRing ℓ-zero
  ring = Carrier , commringstr (0r , 0r) (1r , 0r) _⊕_ _⊗_ ⊖_ ring-laws

  -- conj is a ring homomorphism.
  private
    conj·₁ : ∀ a b c d
      → (a · c + q · (b · d)) + p · (a · d + b · c + p · (b · d))
      ≡ (a + p · b) · (c + p · d) + q · ((- b) · (- d))
    conj·₁ a b c d = solve! R

    conj·₂ : ∀ a b c d
      → - (a · d + b · c + p · (b · d))
      ≡ (a + p · b) · (- d) + (- b) · (c + p · d) + p · ((- b) · (- d))
    conj·₂ a b c d = solve! R

    conj+₁ : ∀ a b c d → (a + c) + p · (b + d) ≡ (a + p · b) + (c + p · d)
    conj+₁ a b c d = solve! R

    conj+₂ : ∀ b d → - (b + d) ≡ (- b) + (- d)
    conj+₂ b d = solve! R

  conj-⊗ : ∀ x y → conj (x ⊗ y) ≡ conj x ⊗ conj y
  conj-⊗ (a , b) (c , d) = ≡-× (conj·₁ a b c d) (conj·₂ a b c d)

  conj-⊕ : ∀ x y → conj (x ⊕ y) ≡ conj x ⊕ conj y
  conj-⊕ (a , b) (c , d) = ≡-× (conj+₁ a b c d) (conj+₂ b d)

  -- Elements of R inside the bigger ring.
  embed : ⟨ R ⟩ → Carrier
  embed a = a , 0r

  norm : Carrier → ⟨ R ⟩
  norm (a , b) = a · a + p · (a · b) - q · (b · b)

  private
    norm₁ : ∀ a b → a · (a + p · b) + q · (b · (- b)) ≡ a · a + p · (a · b) - q · (b · b)
    norm₁ a b = solve! R

    norm₂ : ∀ a b → a · (- b) + b · (a + p · b) + p · (b · (- b)) ≡ 0r
    norm₂ a b = solve! R

    embed₁ : ∀ a b → a · b + q · (0r · 0r) ≡ a · b
    embed₁ a b = solve! R

    embed₂ : ∀ a b → a · 0r + 0r · b + p · (0r · 0r) ≡ 0r
    embed₂ a b = solve! R

  norm-conj : ∀ x → x ⊗ conj x ≡ embed (norm x)
  norm-conj (a , b) = ≡-× (norm₁ a b) (norm₂ a b)

  embed-⊗ : ∀ a b → embed a ⊗ embed b ≡ embed (a · b)
  embed-⊗ a b = ≡-× (embed₁ a b) (embed₂ a b)

  embed-⊕ : ∀ a b → embed a ⊕ embed b ≡ embed (a + b)
  embed-⊕ a b = ≡-× refl (+IdR 0r)

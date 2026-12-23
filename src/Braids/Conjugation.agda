{-
Conjugation in a group:  conj a x = a x a⁻¹.
-}
module Braids.Conjugation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Structure
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Properties using (module GroupTheory)

module Conj (G : Group ℓ-zero) where
  open GroupStr (snd G)
  open GroupTheory G

  conj : ⟨ G ⟩ → ⟨ G ⟩ → ⟨ G ⟩
  conj a x = (a · x) · inv a

  -- a (a⁻¹ x) = x  and  a⁻¹ (a x) = x
  cancel : ∀ a x → a · (inv a · x) ≡ x
  cancel a x = ·Assoc _ _ _ ∙ cong (_· x) (·InvR a) ∙ ·IdL x

  cancel⁻ : ∀ a x → inv a · (a · x) ≡ x
  cancel⁻ a x = ·Assoc _ _ _ ∙ cong (_· x) (·InvL a) ∙ ·IdL x

  conj-1 : ∀ a → conj a 1g ≡ 1g
  conj-1 a = cong (_· inv a) (·IdR a) ∙ ·InvR a

  1-conj : ∀ x → conj 1g x ≡ x
  1-conj x = cong₂ _·_ (·IdL x) inv1g ∙ ·IdR x

  -- Conjugating by a is a homomorphism.
  conj-· : ∀ a x y → conj a (x · y) ≡ conj a x · conj a y
  conj-· a x y =
    (a · (x · y)) · inv a              ≡⟨ cong (_· inv a) (·Assoc a x y) ⟩
    ((a · x) · y) · inv a              ≡⟨ sym (·Assoc _ _ _) ⟩
    (a · x) · (y · inv a)              ≡⟨ cong ((a · x) ·_) (sym (cancel⁻ a _)) ⟩
    (a · x) · (inv a · (a · (y · inv a))) ≡⟨ ·Assoc _ _ _ ⟩
    conj a x · (a · (y · inv a))       ≡⟨ cong (conj a x ·_) (·Assoc _ _ _) ⟩
    conj a x · conj a y                ∎

  conj-inv : ∀ a x → conj a (inv x) ≡ inv (conj a x)
  conj-inv a x = invUniqueR (sym (conj-· a x (inv x)) ∙ cong (conj a) (·InvR x) ∙ conj-1 a)

  -- Conjugating by a product.
  ·-conj : ∀ a b x → conj (a · b) x ≡ conj a (conj b x)
  ·-conj a b x =
    ((a · b) · x) · inv (a · b)        ≡⟨ cong₂ _·_ (sym (·Assoc a b x)) (invDistr a b) ⟩
    (a · (b · x)) · (inv b · inv a)    ≡⟨ ·Assoc _ _ _ ⟩
    ((a · (b · x)) · inv b) · inv a    ≡⟨ cong (_· inv a) (sym (·Assoc _ _ _)) ⟩
    conj a (conj b x)                  ∎

  conj-conj⁻ : ∀ a x → conj a (conj (inv a) x) ≡ x
  conj-conj⁻ a x = sym (·-conj a (inv a) x) ∙ cong (λ c → conj c x) (·InvR a) ∙ 1-conj x

  conj⁻-conj : ∀ a x → conj (inv a) (conj a x) ≡ x
  conj⁻-conj a x = sym (·-conj (inv a) a x) ∙ cong (λ c → conj c x) (·InvL a) ∙ 1-conj x

  conj-conj : ∀ a b x → conj a (conj b x) ≡ conj (conj a b) (conj a x)
  conj-conj a b x = conj-· a (a₁ b x) (inv b) ∙ cong₂ _·_ (conj-· a b x) (conj-inv a b)
    where a₁ = _·_

  -- a x = y a  says  a x a⁻¹ = y
  →conj : ∀ {a x y} → a · x ≡ y · a → conj a x ≡ y
  →conj {a} {x} {y} p = cong (_· inv a) p ∙ sym (·Assoc _ _ _) ∙ cong (y ·_) (·InvR a) ∙ ·IdR y

  conj→ : ∀ {a x y} → conj a x ≡ y → a · x ≡ y · a
  conj→ {a} {x} {y} p = sym (·IdR _) ∙ cong ((a · x) ·_) (sym (·InvL a)) ∙ ·Assoc _ _ _ ∙ cong (_· a) p

  -- Move conjugation to the other side.
  conj⁻ : ∀ {a x y} → conj a x ≡ y → conj (inv a) y ≡ x
  conj⁻ {a} {x} p = cong (conj (inv a)) (sym p) ∙ conj⁻-conj a x

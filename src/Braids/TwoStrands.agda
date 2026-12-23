{-
A check of the definitions: the braid group on two strands is ℤ.

BB 1 has one point, one loop and no relations, so it is a circle, and a braid on
two strands is a number of half twists.  The map to ℤ is exponentSum, and the map
back sends k to the k-th power of σ₀.
-}
module Braids.TwoStrands where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Int
open import Cubical.Data.Nat using (zero ; suc)
open import Cubical.Data.Sigma
open import Cubical.Data.SumFin
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.HITs.S1.Base

open import Braids.BraidGroup
open import Braids.Actions

private
  circle : S¹ → BB 1
  circle base = BB.base
  circle (loop i) = σ fzero i

power : ℤ → B 1
power k = cong circle (intLoop k)

twists : B 1 → ℤ
twists = fst (exponentSum 1)

private
  power-suc : ∀ k → power (sucℤ k) ≡ power k ∙ σ fzero
  power-suc k = cong (cong circle)
      (sym (intLoop-hom k (pos 1)) ∙ cong (intLoop k ∙_) (sym (lUnit loop)))
    ∙ cong-∙ circle (intLoop k) loop

  twists-1 : twists refl ≡ pos 0
  twists-1 = IsGroupHom.pres1 (snd (exponentSum 1))

  twists-suc : ∀ b → twists (b ∙ σ fzero) ≡ sucℤ (twists b)
  twists-suc b = IsGroupHom.pres· (snd (exponentSum 1)) b (σ fzero)
    ∙ cong (twists b +_) (exponentSum-σ 1 fzero)

  power-twists : ∀ b → power (twists b) ≡ b
  power-twists = braidInduction _ (λ _ → trunc _ _ _ _)
    (cong power twists-1)
    (λ { fzero b h → step b ∙ cong (_∙ σ fzero) h })
    (λ { fzero b h → GroupTheory.·CancelR (BraidGroup 1) (σ fzero) (sym (step b) ∙ h) })
    where
    step : ∀ b → power (twists (b ∙ σ fzero)) ≡ power (twists b) ∙ σ fzero
    step b = cong power (twists-suc b) ∙ power-suc (twists b)

  up : ∀ k → twists (power (sucℤ k)) ≡ sucℤ (twists (power k))
  up k = cong twists (power-suc k) ∙ twists-suc (power k)

  down : ∀ k → twists (power (sucℤ k)) ≡ sucℤ k → twists (power k) ≡ k
  down k h = sym (predSuc _) ∙ cong predℤ (sym (up k) ∙ h) ∙ predSuc k

  twists-power : ∀ k → twists (power k) ≡ k
  twists-power (pos zero) = twists-1
  twists-power (pos (suc n)) = up (pos n) ∙ cong sucℤ (twists-power (pos n))
  twists-power (negsuc zero) = down (negsuc zero) twists-1
  twists-power (negsuc (suc n)) = down (negsuc (suc n)) (twists-power (negsuc n))

BraidGroup₂≅ℤ : GroupIso (BraidGroup 1) ℤGroup
BraidGroup₂≅ℤ = iso twists power twists-power power-twists , snd (exponentSum 1)

{-
Tools for proving identities of matrices of roots of unity for every size K.

A K by K matrix acts on vectors  f : ℤ → R  that repeat with period K, so that
f n is the coefficient of |n mod K⟩.  Then sums are over a window 0 … K-1, and

    sum-shift    shifting the summation index does not change a sum of a
                 periodic function
    sum-reflect  nor does replacing n by -n
    sum-swap     two sums can be exchanged
    sum-select   orthogonality: if  O 0 = K  and  O j = 0  for 0 < j < K, then
                 Σₙ g n · O n = K · g 0

and integer powers of an invertible ζ, with

    pow-+        ζ^(a+b) = ζ^a ζ^b
    period       ζ^(a + M t) = ζ^a  when ζ^M = 1
-}
module Braids.RootsOfUnity where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure
open import Cubical.Data.Nat as ℕ using (ℕ ; zero ; suc)
open import Cubical.Data.Nat.Order using (_<_ ; _≤_ ; <-weaken ; suc-≤-suc ; zero-≤ ; ≤-refl)
open import Cubical.Data.Sum using (_⊎_ ; inl ; inr)
open import Cubical.Data.Int as ℤ using (ℤ ; pos ; negsuc ; pos+)
open import Cubical.Data.Sigma
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_ ; distrℤ·)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Instances.Int using (ℤCommRing)
open import Cubical.Algebra.Ring.Properties using (module RingTheory)
open import Cubical.Tactics.CommRingSolver

module RootsOfUnity (R : CommRing ℓ-zero) where
  open CommRingStr (snd R)
  open RingTheory (CommRing→Ring R) using (0LeftAnnihilates ; 0RightAnnihilates)
  open Units R using (inverseUniqueness)

  Vec : Type
  Vec = ℤ → ⟨ R ⟩

  -- The number K in R.
  nat : ℕ → ⟨ R ⟩
  nat zero = 0r
  nat (suc k) = nat k + 1r

  -- -------------------------------------------------------------------------
  -- Integer powers
  -- -------------------------------------------------------------------------

  -- The invertible elements of R, as a group.
  private
    Unit : Type
    Unit = Σ[ r ∈ ⟨ R ⟩ ] Σ[ r' ∈ ⟨ R ⟩ ] r · r' ≡ 1r

    unit≡ : {u v : Unit} → fst u ≡ fst v → u ≡ v
    unit≡ = Σ≡Prop inverseUniqueness

    mul : Unit → Unit → Unit
    mul (r , r' , p) (s , s' , q) = r · s , r' · s' ,
      (sym (rearrange r s r' s') ∙ cong₂ _·_ p q ∙ ·IdL 1r)
      where
      rearrange : ∀ a b c d → (a · c) · (b · d) ≡ (a · b) · (c · d)
      rearrange a b c d = solve! R

    UnitGroup : Group ℓ-zero
    UnitGroup = makeGroup {G = Unit} (1r , 1r , ·IdL 1r) mul
      (λ (r , r' , p) → r' , r , ·Comm r' r ∙ p)
      (isSetΣ is-set λ r → isProp→isSet (inverseUniqueness r))
      (λ _ _ _ → unit≡ (·Assoc _ _ _))
      (λ _ → unit≡ (·IdR _)) (λ _ → unit≡ (·IdL _))
      (λ (r , r' , p) → unit≡ p) (λ (r , r' , p) → unit≡ (·Comm r' r ∙ p))

  module Power (ζ ζ' : ⟨ R ⟩) (ζζ' : ζ · ζ' ≡ 1r) where
    private
      g : Unit
      g = ζ , ζ' , ζζ'

    pow : ℤ → ⟨ R ⟩
    pow a = fst (a ℤ[ UnitGroup ]· g)

    pow-0 : pow (pos 0) ≡ 1r
    pow-0 = refl

    pow-+ : (a b : ℤ) → pow (a ℤ.+ b) ≡ pow a · pow b
    pow-+ a b = cong fst (distrℤ· UnitGroup g a b)

    pow-cong : {a b : ℤ} → a ≡ b → pow a ≡ pow b
    pow-cong = cong pow

    pow-neg : (a : ℤ) → pow a · pow (ℤ.- a) ≡ 1r
    pow-neg a = sym (pow-+ a (ℤ.- a)) ∙ pow-cong (ℤ.-Cancel a)

    module _ (M : ℤ) (ζᴹ : pow M ≡ 1r) where
      private
        multPos : (k : ℕ) → pow (M ℤ.· pos k) ≡ 1r
        multPos zero = pow-cong (ℤ.·AnnihilR M)
        multPos (suc k) =
          pow-cong (step M (pos k))
          ∙ pow-+ (M ℤ.· pos k) M ∙ cong₂ _·_ (multPos k) ζᴹ ∙ ·IdL 1r
          where
          step : ∀ m t → m ℤ.· (t ℤ.+ pos 1) ≡ m ℤ.· t ℤ.+ m
          step m t = solve! ℤCommRing

        mult : (t : ℤ) → pow (M ℤ.· t) ≡ 1r
        mult (pos k) = multPos k
        mult (negsuc k) =
          sym (·IdL _) ∙ cong (_· pow (M ℤ.· negsuc k)) (sym (multPos (suc k)))
          ∙ sym (pow-+ (M ℤ.· pos (suc k)) (M ℤ.· negsuc k)) ∙ pow-cong (flip M (pos (suc k)))
          where
          flip : ∀ m t → m ℤ.· t ℤ.+ m ℤ.· (ℤ.- t) ≡ pos 0
          flip m t = solve! ℤCommRing

      -- THEOREM.  ζ^(a + M t) = ζ^a.
      period : (a t : ℤ) → pow (a ℤ.+ M ℤ.· t) ≡ pow a
      period a t = pow-+ a (M ℤ.· t) ∙ cong (pow a ·_) (mult t) ∙ ·IdR _

  -- -------------------------------------------------------------------------
  -- Sums over a window
  -- -------------------------------------------------------------------------

  -- sum k f = f 0 + f 1 + … + f (k-1)
  sum : ℕ → Vec → ⟨ R ⟩
  sum zero f = 0r
  sum (suc k) f = sum k f + f (pos k)

  sum-ext : (k : ℕ) {f g : Vec} → (∀ j → f j ≡ g j) → sum k f ≡ sum k g
  sum-ext k h = cong (sum k) (funExt h)

  sum-0 : (k : ℕ) → sum k (λ _ → 0r) ≡ 0r
  sum-0 zero = refl
  sum-0 (suc k) = cong (_+ 0r) (sum-0 k) ∙ +IdR 0r

  sum-1 : (k : ℕ) → sum k (λ _ → 1r) ≡ nat k
  sum-1 zero = refl
  sum-1 (suc k) = cong (_+ 1r) (sum-1 k)

  sum-+ : (k : ℕ) (f g : Vec) → sum k (λ j → f j + g j) ≡ sum k f + sum k g
  sum-+ zero f g = sym (+IdR 0r)
  sum-+ (suc k) f g = cong (_+ (f (pos k) + g (pos k))) (sum-+ k f g) ∙ swap _ _ _ _
    where
    swap : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
    swap a b c d = solve! R

  -- c · Σ f = Σ c · f
  sum-scale : (k : ℕ) (c : ⟨ R ⟩) (f : Vec) → c · sum k f ≡ sum k (λ j → c · f j)
  sum-scale zero c f = 0RightAnnihilates c
  sum-scale (suc k) c f = ·DistR+ c _ _ ∙ cong (_+ c · f (pos k)) (sum-scale k c f)

  sum-swap : (k l : ℕ) (F : ℤ → ℤ → ⟨ R ⟩)
    → sum k (λ i → sum l (F i)) ≡ sum l (λ j → sum k (λ i → F i j))
  sum-swap zero l F = sym (sum-0 l)
  sum-swap (suc k) l F = cong (_+ sum l (F (pos k))) (sum-swap k l F)
    ∙ sym (sum-+ l (λ j → sum k (λ i → F i j)) (F (pos k)))

  Periodic : ℕ → Vec → Type
  Periodic K f = ∀ j → f (j ℤ.+ pos K) ≡ f j

  periodic-shift : (K : ℕ) (f : Vec) → Periodic K f → (c : ℤ) → Periodic K (λ j → f (j ℤ.+ c))
  periodic-shift K f p c j = cong f (re j c (pos K)) ∙ p (j ℤ.+ c)
    where
    re : ∀ j c k → (j ℤ.+ k) ℤ.+ c ≡ (j ℤ.+ c) ℤ.+ k
    re j c k = solve! ℤCommRing

  private
    -- Σ f(j+1) + f 0 = Σ f j + f k
    sum-step : (k : ℕ) (f : Vec) → sum k (λ j → f (j ℤ.+ pos 1)) + f (pos 0) ≡ sum k f + f (pos k)
    sum-step zero f = refl
    sum-step (suc k) f = swap _ _ _ ∙ cong (_+ f (pos (suc k))) (sum-step k f)
      where
      swap : ∀ a b c → (a + b) + c ≡ (a + c) + b
      swap a b c = solve! R

    cancel : (a b c : ⟨ R ⟩) → a + c ≡ b + c → a ≡ b
    cancel a b c p = sym (lhs a c) ∙ cong (_+ (- c)) p ∙ lhs b c
      where
      lhs : ∀ x y → (x + y) + (- y) ≡ x
      lhs x y = solve! R

    sum-shift-1 : (K : ℕ) (f : Vec) → Periodic K f → sum K (λ j → f (j ℤ.+ pos 1)) ≡ sum K f
    sum-shift-1 K f p = cancel _ _ (f (pos 0))
      (sum-step K f ∙ cong (sum K f +_) (cong f (sym (zl (pos K))) ∙ p (pos 0)))
      where
      zl : ∀ a → pos 0 ℤ.+ a ≡ a
      zl a = solve! ℤCommRing

    sum-shift-pos : (K : ℕ) (f : Vec) → Periodic K f → (n : ℕ) → sum K (λ j → f (j ℤ.+ pos n)) ≡ sum K f
    sum-shift-pos K f p zero = refl
    sum-shift-pos K f p (suc n) =
      sum-ext K (λ j → cong f (re j (pos n) (pos 1)))
      ∙ sum-shift-1 K (λ j → f (j ℤ.+ pos n)) (periodic-shift K f p (pos n)) ∙ sum-shift-pos K f p n
      where
      re : ∀ j a u → (j ℤ.+ a) ℤ.+ u ≡ (j ℤ.+ u) ℤ.+ a
      re j a u = solve! ℤCommRing

  -- THEOREM.  Shifting the index does not change the sum of a periodic function.
  sum-shift : (K : ℕ) (f : Vec) → Periodic K f → (c : ℤ) → sum K (λ j → f (j ℤ.+ c)) ≡ sum K f
  sum-shift K f p (pos n) = sum-shift-pos K f p n
  sum-shift K f p (negsuc n) =
    sym (sum-shift-pos K (λ j → f (j ℤ.+ negsuc n)) (periodic-shift K f p (negsuc n)) (suc n))
    ∙ sum-ext K (λ j → cong f (back j (pos (suc n))))
    where
    back : ∀ j a → (j ℤ.+ a) ℤ.+ (ℤ.- a) ≡ j
    back j a = solve! ℤCommRing

  private
    -- Σ_{j ≤ k} g (k - j) = Σ_{j ≤ k} g j
    sum-rev : (k : ℕ) (g : Vec) → sum (suc k) (λ j → g (pos k ℤ.- j)) ≡ sum (suc k) g
    sum-rev zero g = cong (λ x → 0r + g x) (ℤ.-Cancel (pos 0))
    sum-rev (suc k) g =
      cong₂ _+_
        (sum-ext (suc k) (λ j → cong g (re k j)) ∙ sum-rev k (λ j → g (j ℤ.+ pos 1)))
        (cong g (ℤ.-Cancel (pos (suc k))))
      ∙ sum-step (suc k) g
      where
      re : ∀ k j → pos (suc k) ℤ.- j ≡ (pos k ℤ.- j) ℤ.+ pos 1
      re k j = solve-it (pos k) j (pos 1)
        where
        solve-it : ∀ a b u → (a ℤ.+ u) ℤ.- b ≡ (a ℤ.- b) ℤ.+ u
        solve-it a b u = solve! ℤCommRing

  -- THEOREM.  Replacing n by -n does not change the sum of a periodic function.
  sum-reflect : (K : ℕ) (f : Vec) → Periodic K f → sum K (λ j → f (ℤ.- j)) ≡ sum K f
  sum-reflect zero f p = refl
  sum-reflect (suc k) f p =
    sum-ext (suc k) (λ j → cong f (re k j))
    ∙ sum-rev k (λ x → f (x ℤ.+ (ℤ.- pos k)))
    ∙ sum-shift (suc k) f p (ℤ.- pos k)
    where
    re : ∀ k j → ℤ.- j ≡ (pos k ℤ.- j) ℤ.+ (ℤ.- pos k)
    re k j = solve-it (pos k) j
      where
      solve-it : ∀ a b → ℤ.- b ≡ (a ℤ.- b) ℤ.+ (ℤ.- a)
      solve-it a b = solve! ℤCommRing

  -- THEOREM.  Orthogonality: Σₙ g n · O n = K · g 0.
  module _ (K : ℕ) (O : Vec) (O-0 : O (pos 0) ≡ nat K)
    (O-j : ∀ j → 0 < j → j < K → O (pos j) ≡ 0r) where

    private
      up : (k : ℕ) → suc k ≤ K → (g : Vec) → sum (suc k) (λ n → g n · O n) ≡ nat K · g (pos 0)
      up zero _ g = +IdL _ ∙ cong (g (pos 0) ·_) O-0 ∙ ·Comm _ _
      up (suc k) le g = cong₂ _+_ (up k (<-weaken le) g)
        (cong (g (pos (suc k)) ·_) (O-j (suc k) (suc-≤-suc zero-≤) le) ∙ 0RightAnnihilates _)
        ∙ +IdR _

    sum-select : (g : Vec) → sum K (λ n → g n · O n) ≡ nat K · g (pos 0)
    sum-select g = cases (split K)
      where
      F : Vec
      F n = g n · O n

      split : (n : ℕ) → (n ≡ 0) ⊎ (Σ[ k ∈ ℕ ] suc k ≡ n)
      split zero = inl refl
      split (suc k) = inr (k , refl)

      cases : (K ≡ 0) ⊎ (Σ[ k ∈ ℕ ] suc k ≡ K) → sum K F ≡ nat K · g (pos 0)
      cases (inl e) = subst (λ K' → sum K' F ≡ nat K' · g (pos 0)) (sym e)
        (sym (0LeftAnnihilates (g (pos 0))))
      cases (inr (k , e)) = subst (λ K' → sum K' F ≡ nat K · g (pos 0)) e
        (up k (subst (suc k ≤_) e ≤-refl) g)

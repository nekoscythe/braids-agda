{-
Gaussian binomial coefficients in any commutative ring, and an identity of Gauss.

FINITE SUMS AND PRODUCTS over 0 … n-1 of functions on ℕ:

    ∑ n f = f 0 + … + f (n-1)          ∏ n f = f 0 · … · f (n-1)

THE COEFFICIENTS.  Fix an invertible ζ and an integer a, and write  x = ζ^a.
The Gaussian binomial coefficients  B m k  (the textbook's [m k] at q = x) are
defined by the q-Pascal rule

    B m 0 = 1      B 0 (k+1) = 0      B (m+1) (k+1) = B m k + x^(k+1) B m (k+1)

THE THEOREMS:

    B-vanish     B m (m+1) = 0
    pascal₂      the other q-Pascal rule  B (m+1) (k+1) = x^(m-k) B m k + B m (k+1)
    B-falling    B m k · ∏_{j<k} (1 - x^(j+1)) = ∏_{j<k} (1 - x^(m-j))
    B-at-root    if x^(m+1) = 1 and every 1 - x^j with 0 < j ≤ m is invertible,
                 then  B m k = ∏_{j<k} (- x^(-(j+1)))  for k ≤ m
    gauss-H      when a = 2c, so that x = s² with s = ζ^c:
                     Σ_{k≤m} B m k s^k = ∏_{j=1}^{m} (1 + s^j)

The last is a classical identity of Gauss.  With m + 1 the order of x, B-at-root
turns its left side into a sum of powers of ζ with a quadratic exponent, and that
is how Braids.GaussSum computes the Gauss sum as a product.

A note on the proofs.  As in Braids.TorusAllK, each equation of exponents is proved
by the ring solver with every number written as a variable u, and then used with
u = 1: Agda simplifies  x + 1  to  sucℤ x  before the solver sees it.
-}
module Braids.GaussianBinomials where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Structure
open import Cubical.Data.Nat as ℕ using (ℕ ; zero ; suc)
open import Cubical.Data.Nat.Order using (_<_ ; _≤_ ; suc-≤-suc ; pred-≤-pred ; ≤-suc ; <-weaken ; ≤-refl)
open import Cubical.Data.Int as ℤ using (ℤ ; pos ; negsuc)
open import Cubical.Data.Sigma
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Instances.Int using (ℤCommRing)
open import Cubical.Algebra.Ring.Properties using (module RingTheory)
open import Cubical.Tactics.CommRingSolver

open import Braids.RootsOfUnity

-- ---------------------------------------------------------------------------
-- Finite sums and products, and invertible elements
-- ---------------------------------------------------------------------------

module Products (R : CommRing ℓ-zero) where
  open CommRingStr (snd R)
  open RingTheory (CommRing→Ring R) using (0LeftAnnihilates ; 0RightAnnihilates)

  ∑ : ℕ → (ℕ → ⟨ R ⟩) → ⟨ R ⟩
  ∑ zero f = 0r
  ∑ (suc n) f = ∑ n f + f n

  ∏ : ℕ → (ℕ → ⟨ R ⟩) → ⟨ R ⟩
  ∏ zero f = 1r
  ∏ (suc n) f = ∏ n f · f n

  ∑-ext : (n : ℕ) {f g : ℕ → ⟨ R ⟩} → (∀ j → f j ≡ g j) → ∑ n f ≡ ∑ n g
  ∑-ext n h = cong (∑ n) (funExt h)

  ∏-ext : (n : ℕ) {f g : ℕ → ⟨ R ⟩} → (∀ j → f j ≡ g j) → ∏ n f ≡ ∏ n g
  ∏-ext n h = cong (∏ n) (funExt h)

  -- Only the values at j < n matter.
  ∑-ext< : (n : ℕ) {f g : ℕ → ⟨ R ⟩} → (∀ j → j < n → f j ≡ g j) → ∑ n f ≡ ∑ n g
  ∑-ext< zero h = refl
  ∑-ext< (suc n) h = cong₂ _+_ (∑-ext< n (λ j p → h j (≤-suc p))) (h n ≤-refl)

  ∑-front : (n : ℕ) (f : ℕ → ⟨ R ⟩) → ∑ (suc n) f ≡ f 0 + ∑ n (λ j → f (suc j))
  ∑-front zero f = +IdL (f 0) ∙ sym (+IdR (f 0))
  ∑-front (suc n) f = cong (_+ f (suc n)) (∑-front n f) ∙ sym (+Assoc _ _ _)

  ∏-front : (n : ℕ) (f : ℕ → ⟨ R ⟩) → ∏ (suc n) f ≡ f 0 · ∏ n (λ j → f (suc j))
  ∏-front zero f = ·IdL (f 0) ∙ sym (·IdR (f 0))
  ∏-front (suc n) f = cong (_· f (suc n)) (∏-front n f) ∙ sym (·Assoc _ _ _)

  ∑-+ : (n : ℕ) (f g : ℕ → ⟨ R ⟩) → ∑ n (λ j → f j + g j) ≡ ∑ n f + ∑ n g
  ∑-+ zero f g = sym (+IdR 0r)
  ∑-+ (suc n) f g = cong (_+ (f n + g n)) (∑-+ n f g) ∙ swap _ _ _ _
    where
    swap : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
    swap a b c d = solve! R

  ∑-scale : (n : ℕ) (c : ⟨ R ⟩) (f : ℕ → ⟨ R ⟩) → c · ∑ n f ≡ ∑ n (λ j → c · f j)
  ∑-scale zero c f = 0RightAnnihilates c
  ∑-scale (suc n) c f = ·DistR+ c _ _ ∙ cong (_+ c · f n) (∑-scale n c f)

  ∏-· : (n : ℕ) (f g : ℕ → ⟨ R ⟩) → ∏ n (λ j → f j · g j) ≡ ∏ n f · ∏ n g
  ∏-· zero f g = sym (·IdL 1r)
  ∏-· (suc n) f g = cong (_· (f n · g n)) (∏-· n f g) ∙ swap _ _ _ _
    where
    swap : ∀ a b c d → (a · b) · (c · d) ≡ (a · c) · (b · d)
    swap a b c d = solve! R

  -- The sum over 0 … n-1 of RootsOfUnity is the same sum.
  sum≡∑ : (n : ℕ) (f : ℤ → ⟨ R ⟩) → RootsOfUnity.sum R n f ≡ ∑ n (λ j → f (pos j))
  sum≡∑ zero f = refl
  sum≡∑ (suc n) f = cong (_+ f (pos n)) (sum≡∑ n f)

  Invertible : ⟨ R ⟩ → Type
  Invertible x = Σ[ y ∈ ⟨ R ⟩ ] x · y ≡ 1r

  inv-1 : Invertible 1r
  inv-1 = 1r , ·IdL 1r

  inv-· : {x y : ⟨ R ⟩} → Invertible x → Invertible y → Invertible (x · y)
  inv-· {x} {y} (x' , p) (y' , q) = x' · y' , r x y x' y' ∙ cong₂ _·_ p q ∙ ·IdL 1r
    where
    r : ∀ a b c d → (a · b) · (c · d) ≡ (a · c) · (b · d)
    r a b c d = solve! R

  inv-∏ : (n : ℕ) (f : ℕ → ⟨ R ⟩) → (∀ j → j < n → Invertible (f j)) → Invertible (∏ n f)
  inv-∏ zero f h = inv-1
  inv-∏ (suc n) f h = inv-· (inv-∏ n f (λ j p → h j (≤-suc p))) (h n ≤-refl)

  -- An invertible factor cancels.
  cancel-inv : {x y u : ⟨ R ⟩} → Invertible u → x · u ≡ y · u → x ≡ y
  cancel-inv {x} {y} {u} (u' , p) q =
    sym (r x) ∙ cong (λ z → z · u') q ∙ r y
    where
    r : ∀ z → (z · u) · u' ≡ z
    r z = sym (·Assoc z u u') ∙ cong (z ·_) p ∙ ·IdR z

-- ---------------------------------------------------------------------------
-- Gaussian binomial coefficients at x = ζ^a
-- ---------------------------------------------------------------------------

module GaussianBinomials (R : CommRing ℓ-zero) (open CommRingStr (snd R))
  (ζ ζ' : ⟨ R ⟩) (ζζ' : ζ · ζ' ≡ 1r) (a : ℤ) where
  open RingTheory (CommRing→Ring R) using (0LeftAnnihilates ; 0RightAnnihilates)
  open RootsOfUnity R using (module Power)
  open Power ζ ζ' ζζ'
  open Products R

  -- x^n, for x = ζ^a.
  X : ℤ → ⟨ R ⟩
  X n = pow (a ℤ.· n)

  X-0 : X (pos 0) ≡ 1r
  X-0 = pow-cong (ℤ.·AnnihilR a)

  X-+ : (m n : ℤ) → X m · X n ≡ X (m ℤ.+ n)
  X-+ m n = sym (pow-+ (a ℤ.· m) (a ℤ.· n)) ∙ pow-cong (sym (ℤ.·DistR+ a m n))

  B : ℕ → ℕ → ⟨ R ⟩
  B m zero = 1r
  B zero (suc k) = 0r
  B (suc m) (suc k) = B m k + X (pos (suc k)) · B m (suc k)

  -- THEOREM.  B m (m+1) = 0.
  B-vanish : (m : ℕ) → B m (suc m) ≡ 0r
  B-vanish m = go m 0
    where
    go : (m d : ℕ) → B m (suc (d ℕ.+ m)) ≡ 0r
    go zero d = refl
    go (suc m) d =
      cong₂ (λ y z → B m y + X (pos (suc (d ℕ.+ suc m))) · B m z)
        (ℕ.+-suc d m) (cong suc (ℕ.+-suc d m))
      ∙ cong₂ (λ y z → y + X (pos (suc (d ℕ.+ suc m))) · z) (go m d) (go m (suc d))
      ∙ cong (0r +_) (0RightAnnihilates _) ∙ +IdR 0r

  -- -------------------------------------------------------------------------
  -- The second q-Pascal rule
  -- -------------------------------------------------------------------------

  private
    pascal₂-step : (m k : ℕ)
      → B (suc m) (suc k) ≡ X (pos m ℤ.- pos k) · B m k + B m (suc k)
      → B (suc m) (suc (suc k)) ≡ X (pos m ℤ.- pos (suc k)) · B m (suc k) + B m (suc (suc k))
      → B (suc (suc m)) (suc (suc k))
        ≡ X (pos (suc m) ℤ.- pos (suc k)) · B (suc m) (suc k) + B (suc m) (suc (suc k))
    pascal₂-step m k ih₀ ih₁ =
      cong₂ (λ y z → y + q · z) ih₀ ih₁
      ∙ r p q t s' b₀ b₁ b₂
      ∙ cong (λ e → (p · (b₀ + s' · b₁) + (b₁ + q · b₂)) + e · b₁) zero-term
      ∙ cong ((p · (b₀ + s' · b₁) + (b₁ + q · b₂)) +_) (0LeftAnnihilates b₁)
      ∙ +IdR (p · (b₀ + s' · b₁) + (b₁ + q · b₂))
      ∙ cong (λ y → y · (b₀ + s' · b₁) + (b₁ + q · b₂)) (cong X (e₀ (pos m) (pos k) (pos 1)))
      where
      p q t s' b₀ b₁ b₂ : ⟨ R ⟩
      p = X (pos m ℤ.- pos k)
      q = X (pos (suc (suc k)))
      t = X (pos m ℤ.- pos (suc k))
      s' = X (pos (suc k))
      b₀ = B m k
      b₁ = B m (suc k)
      b₂ = B m (suc (suc k))
      r : ∀ p q t s b₀ b₁ b₂
        → (p · b₀ + b₁) + q · (t · b₁ + b₂)
          ≡ (p · (b₀ + s · b₁) + (b₁ + q · b₂)) + (q · t - p · s) · b₁
      r p q t s b₀ b₁ b₂ = solve! R
      e₀ : ∀ m k u → m ℤ.- k ≡ (m ℤ.+ u) ℤ.- (k ℤ.+ u)
      e₀ m k u = solve! ℤCommRing
      e₁ : ∀ m k u → (k ℤ.+ u) ℤ.+ u ℤ.+ (m ℤ.- (k ℤ.+ u)) ≡ m ℤ.+ u
      e₁ m k u = solve! ℤCommRing
      e₂ : ∀ m k u → (m ℤ.- k) ℤ.+ (k ℤ.+ u) ≡ m ℤ.+ u
      e₂ m k u = solve! ℤCommRing
      zero-term : q · t - p · s' ≡ 0r
      zero-term = cong₂ _-_ (X-+ (pos (suc (suc k))) (pos m ℤ.- pos (suc k)) ∙ cong X (e₁ (pos m) (pos k) (pos 1)))
                            (X-+ (pos m ℤ.- pos k) (pos (suc k)) ∙ cong X (e₂ (pos m) (pos k) (pos 1)))
                  ∙ +InvR (X (pos (suc m)))

  -- THEOREM.  B (m+1) (k+1) = x^(m-k) B m k + B m (k+1).
  pascal₂ : (m k : ℕ) → B (suc m) (suc k) ≡ X (pos m ℤ.- pos k) · B m k + B m (suc k)
  pascal₂ zero zero =
    cong (1r +_) (0RightAnnihilates _) ∙ +IdR 1r
    ∙ sym (cong (_+ 0r) (·IdR _ ∙ X-0) ∙ +IdR 1r)
  pascal₂ zero (suc k) =
    +IdL _ ∙ 0RightAnnihilates _ ∙ sym (cong (_+ 0r) (0RightAnnihilates _) ∙ +IdR 0r)
  pascal₂ (suc m) zero =
    cong (λ y → 1r + X (pos 1) · y) (pascal₂ m 0)
    ∙ r (X (pos 1)) (X (pos m ℤ.- pos 0)) (B m 1)
    ∙ cong (λ y → y · 1r + B (suc m) 1) (X-+ _ _ ∙ cong X (e (pos m) (pos 1)))
    where
    r : ∀ x₁ xₘ b → 1r + x₁ · (xₘ · 1r + b) ≡ (x₁ · xₘ) · 1r + (1r + x₁ · b)
    r x₁ xₘ b = solve! R
    e : ∀ m u → u ℤ.+ (m ℤ.- pos 0) ≡ (m ℤ.+ u) ℤ.- pos 0
    e m u = solve! ℤCommRing
  pascal₂ (suc m) (suc k) = pascal₂-step m k (pascal₂ m k) (pascal₂ m (suc k))

  -- -------------------------------------------------------------------------
  -- The coefficients as quotients of products
  -- -------------------------------------------------------------------------

  -- E k = (1 - x)(1 - x²) … (1 - x^k)
  E : ℕ → ⟨ R ⟩
  E k = ∏ k (λ j → 1r - X (pos (suc j)))

  -- D m k = (1 - x^m)(1 - x^(m-1)) … (1 - x^(m-k+1))
  D : ℕ → ℕ → ⟨ R ⟩
  D m k = ∏ k (λ j → 1r - X (pos m ℤ.- pos j))

  -- THEOREM.  B m k · E k = D m k.
  B-falling : (m k : ℕ) → B m k · E k ≡ D m k
  B-falling m zero = ·IdR 1r
  B-falling zero (suc k) =
    0LeftAnnihilates _
    ∙ sym (∏-front k (λ j → 1r - X (pos 0 ℤ.- pos j))
           ∙ cong (_· ∏ k (λ j → 1r - X (pos 0 ℤ.- pos (suc j)))) (cong (λ y → 1r - y) X-0 ∙ +InvR 1r)
           ∙ 0LeftAnnihilates _)
  B-falling (suc m) (suc k) =
    r₁ (B m k) (X (pos (suc k))) (B m (suc k)) (E k)
    ∙ cong₂ (λ y z → y · (1r - X (pos (suc k))) + X (pos (suc k)) · z)
        (B-falling m k) (B-falling m (suc k))
    ∙ r₂ (D m k) (X (pos (suc k))) (X (pos m ℤ.- pos k))
    ∙ cong (λ y → D m k · (1r - y)) (X-+ _ _ ∙ cong X (e₁ (pos m) (pos k) (pos 1)))
    ∙ ·Comm _ _
    ∙ sym (∏-front k (λ j → 1r - X (pos (suc m) ℤ.- pos j))
           ∙ cong₂ _·_ refl
               (∏-ext k (λ j → cong (λ y → 1r - X y) (sym (e₂ (pos m) (pos j) (pos 1))))))
    where
    r₁ : ∀ b₀ t b₁ e → (b₀ + t · b₁) · (e · (1r - t)) ≡ (b₀ · e) · (1r - t) + t · (b₁ · (e · (1r - t)))
    r₁ b₀ t b₁ e = solve! R
    r₂ : ∀ d t y → d · (1r - t) + t · (d · (1r - y)) ≡ d · (1r - t · y)
    r₂ d t y = solve! R
    e₁ : ∀ m k u → (k ℤ.+ u) ℤ.+ (m ℤ.- k) ≡ (m ℤ.+ u) ℤ.- pos 0
    e₁ m k u = solve! ℤCommRing
    e₂ : ∀ m j u → m ℤ.- j ≡ (m ℤ.+ u) ℤ.- (j ℤ.+ u)
    e₂ m j u = solve! ℤCommRing

  -- THEOREM.  At a root of unity of order m + 1 the coefficients are powers of x.
  module _ (m : ℕ) (xᵐ⁺¹ : X (pos (suc m)) ≡ 1r)
    (inv : ∀ j → j < m → Invertible (1r - X (pos (suc j)))) where

    B-at-root : (k : ℕ) → k ≤ m → B m k ≡ ∏ k (λ j → - X (ℤ.- pos (suc j)))
    B-at-root k k≤m =
      cancel-inv (inv-∏ k (λ j → 1r - X (pos (suc j)))
                   (λ j j<k → inv j (≤-trans' j<k k≤m)))
        (B-falling m k
         ∙ ∏-ext k factor
         ∙ ∏-· k (λ j → - X (ℤ.- pos (suc j))) (λ j → 1r - X (pos (suc j))))
      where
      ≤-trans' : {j k m : ℕ} → j < k → k ≤ m → j < m
      ≤-trans' (d , p) (d' , q) = d' ℕ.+ d , sym (ℕ.+-assoc d' d _) ∙ cong (d' ℕ.+_) p ∙ q

      -- x^(m-j) = x^(-(j+1)), and x^(-(j+1)) x^(j+1) = 1.
      shift : ∀ j → X (pos m ℤ.- pos j) ≡ X (ℤ.- pos (suc j))
      shift j = cong X (e (pos m) (pos j) (pos 1))
        ∙ sym (X-+ (ℤ.- (pos j ℤ.+ pos 1)) (pos m ℤ.+ pos 1))
        ∙ cong (X (ℤ.- pos (suc j)) ·_) xᵐ⁺¹ ∙ ·IdR _
        where
        e : ∀ m j u → m ℤ.- j ≡ ℤ.- (j ℤ.+ u) ℤ.+ (m ℤ.+ u)
        e m j u = solve! ℤCommRing

      cancel : ∀ j → X (ℤ.- pos (suc j)) · X (pos (suc j)) ≡ 1r
      cancel j = X-+ _ _ ∙ cong X (ℤ.-Cancel' (pos (suc j))) ∙ X-0

      factor : ∀ j → 1r - X (pos m ℤ.- pos j)
                   ≡ (- X (ℤ.- pos (suc j))) · (1r - X (pos (suc j)))
      factor j = cong (λ y → 1r - y) (shift j)
        ∙ r (X (ℤ.- pos (suc j)))
        ∙ cong (- X (ℤ.- pos (suc j)) +_) (sym (cancel j))
        ∙ sym (s (X (ℤ.- pos (suc j))) (X (pos (suc j))))
        where
        r : ∀ y → 1r - y ≡ - y + 1r
        r y = solve! R
        s : ∀ y x → (- y) · (1r - x) ≡ - y + y · x
        s y x = solve! R

  -- -------------------------------------------------------------------------
  -- Gauss's identity
  -- -------------------------------------------------------------------------

  -- HN N m c = Σ_{k<N} B m k ζ^(c k),  H m c = HN (m+1) m c.
  HN : ℕ → ℕ → ℤ → ⟨ R ⟩
  HN N m c = ∑ N (λ k → B m k · pow (c ℤ.· pos k))

  H : ℕ → ℤ → ⟨ R ⟩
  H m c = HN (suc m) m c

  private
    pow-c0 : (c : ℤ) → pow (c ℤ.· pos 0) ≡ 1r
    pow-c0 c = pow-cong (ℤ.·AnnihilR c)

    first : (m : ℕ) (c : ℤ) → B m 0 · pow (c ℤ.· pos 0) ≡ 1r
    first m c = ·IdL _ ∙ pow-c0 c

    HN-top : (m : ℕ) (c : ℤ) → HN (suc (suc m)) m c ≡ H m c
    HN-top m c = cong (H m c +_) (cong (_· pow (c ℤ.· pos (suc m))) (B-vanish m) ∙ 0LeftAnnihilates _) ∙ +IdR _

  -- H (m+1) c = ζ^c H m c + H m (a + c), from the first q-Pascal rule.
  H-pascal₁ : (m : ℕ) (c : ℤ) → H (suc m) c ≡ pow c · H m c + H m (a ℤ.+ c)
  H-pascal₁ m c =
    ∑-front (suc m) (λ k → B (suc m) k · pow (c ℤ.· pos k))
    ∙ cong₂ _+_ (first (suc m) c)
        (∑-ext (suc m) term
         ∙ ∑-+ (suc m) _ _
         ∙ cong (_+ ∑ (suc m) (λ k → B m (suc k) · pow ((a ℤ.+ c) ℤ.· pos (suc k))))
             (sym (∑-scale (suc m) (pow c) _)))
    ∙ r _ _ _
    ∙ cong (pow c · H m c +_)
        (cong (_+ ∑ (suc m) (λ k → B m (suc k) · pow ((a ℤ.+ c) ℤ.· pos (suc k)))) (sym (first m (a ℤ.+ c)))
         ∙ sym (∑-front (suc m) (λ k → B m k · pow ((a ℤ.+ c) ℤ.· pos k))) ∙ HN-top m (a ℤ.+ c))
    where
    r : ∀ o p q → o + (p + q) ≡ p + (o + q)
    r o p q = solve! R
    e₁ : ∀ c k u → c ℤ.· (k ℤ.+ u) ≡ c ℤ.· u ℤ.+ c ℤ.· k
    e₁ c k u = solve! ℤCommRing
    e₂ : ∀ a c k u → a ℤ.· (k ℤ.+ u) ℤ.+ c ℤ.· (k ℤ.+ u) ≡ (a ℤ.+ c) ℤ.· (k ℤ.+ u)
    e₂ a c k u = solve! ℤCommRing
    term : ∀ k → B (suc m) (suc k) · pow (c ℤ.· pos (suc k))
               ≡ pow c · (B m k · pow (c ℤ.· pos k)) + B m (suc k) · pow ((a ℤ.+ c) ℤ.· pos (suc k))
    term k = s (B m k) (X (pos (suc k))) (B m (suc k)) (pow (c ℤ.· pos (suc k)))
      ∙ cong₂ (λ y z → B m k · y + B m (suc k) · z)
          (pow-cong (e₁ c (pos k) (pos 1) ∙ cong (ℤ._+ c ℤ.· pos k) (ℤ.·IdR c)) ∙ pow-+ c (c ℤ.· pos k))
          (sym (pow-+ (a ℤ.· pos (suc k)) (c ℤ.· pos (suc k))) ∙ pow-cong (e₂ a c (pos k) (pos 1)))
      ∙ cong (_+ B m (suc k) · pow ((a ℤ.+ c) ℤ.· pos (suc k))) (t (B m k) (pow c) (pow (c ℤ.· pos k)))
      where
      s : ∀ b₀ x b₁ w → (b₀ + x · b₁) · w ≡ b₀ · w + b₁ · (x · w)
      s b₀ x b₁ w = solve! R
      t : ∀ b p q → b · (p · q) ≡ p · (b · q)
      t b p q = solve! R

  -- H (m+1) c = H m c + ζ^(c + a m) H m (c - a), from the second q-Pascal rule.
  H-pascal₂ : (m : ℕ) (c : ℤ) → H (suc m) c ≡ H m c + pow (c ℤ.+ a ℤ.· pos m) · H m (c ℤ.- a)
  H-pascal₂ m c =
    ∑-front (suc m) (λ k → B (suc m) k · pow (c ℤ.· pos k))
    ∙ cong₂ _+_ (first (suc m) c)
        (∑-ext (suc m) term
         ∙ ∑-+ (suc m) _ _
         ∙ cong (∑ (suc m) (λ k → B m (suc k) · pow (c ℤ.· pos (suc k))) +_)
             (sym (∑-scale (suc m) (pow (c ℤ.+ a ℤ.· pos m)) _)))
    ∙ +Assoc _ _ _
    ∙ cong (_+ pow (c ℤ.+ a ℤ.· pos m) · H m (c ℤ.- a))
        (cong (_+ ∑ (suc m) (λ k → B m (suc k) · pow (c ℤ.· pos (suc k)))) (sym (first m c))
         ∙ sym (∑-front (suc m) (λ k → B m k · pow (c ℤ.· pos k))) ∙ HN-top m c)
    where
    e : ∀ a c m k u → a ℤ.· (m ℤ.- k) ℤ.+ c ℤ.· (k ℤ.+ u)
                    ≡ (c ℤ.· u ℤ.+ a ℤ.· m) ℤ.+ (c ℤ.- a) ℤ.· k
    e a c m k u = solve! ℤCommRing
    term : ∀ k → B (suc m) (suc k) · pow (c ℤ.· pos (suc k))
               ≡ B m (suc k) · pow (c ℤ.· pos (suc k))
                 + pow (c ℤ.+ a ℤ.· pos m) · (B m k · pow ((c ℤ.- a) ℤ.· pos k))
    term k = cong (_· pow (c ℤ.· pos (suc k))) (pascal₂ m k)
      ∙ s (X (pos m ℤ.- pos k)) (B m k) (B m (suc k)) (pow (c ℤ.· pos (suc k)))
      ∙ cong (λ y → B m (suc k) · pow (c ℤ.· pos (suc k)) + y · B m k)
          (sym (pow-+ (a ℤ.· (pos m ℤ.- pos k)) (c ℤ.· pos (suc k)))
           ∙ pow-cong (e a c (pos m) (pos k) (pos 1) ∙ cong (λ z → (z ℤ.+ a ℤ.· pos m) ℤ.+ (c ℤ.- a) ℤ.· pos k) (ℤ.·IdR c))
           ∙ pow-+ (c ℤ.+ a ℤ.· pos m) ((c ℤ.- a) ℤ.· pos k))
      ∙ cong (B m (suc k) · pow (c ℤ.· pos (suc k)) +_) (t _ _ _)
      where
      s : ∀ x b₀ b₁ w → (x · b₀ + b₁) · w ≡ b₁ · w + (x · w) · b₀
      s x b₀ b₁ w = solve! R
      t : ∀ p q b → (p · q) · b ≡ p · (b · q)
      t p q b = solve! R

  -- THEOREM (Gauss).  When x = s² with s = ζ^c:
  --     Σ_{k≤m} B m k s^k = ∏_{j<m} (1 + s^(j+1))   and   Σ_{k≤m} B m k s^(-k) = s^(-m) Σ_{k≤m} B m k s^k
  module _ (c : ℤ) (a≡2c : a ≡ c ℤ.+ c) where

    private
      H0 : (e : ℤ) → H 0 e ≡ 1r
      H0 e = +IdL _ ∙ first 0 e

      neg0 : pow (ℤ.- (c ℤ.· pos 0)) ≡ 1r
      neg0 = pow-cong (cong ℤ.-_ (ℤ.·AnnihilR c))

      down : a ℤ.+ ℤ.- c ≡ c
      down = cong (ℤ._+ ℤ.- c) a≡2c ∙ e c
        where
        e : ∀ c → (c ℤ.+ c) ℤ.+ ℤ.- c ≡ c
        e c = solve! ℤCommRing

      up : c ℤ.- a ≡ ℤ.- c
      up = cong (λ b → c ℤ.- b) a≡2c ∙ e c
        where
        e : ∀ c → c ℤ.- (c ℤ.+ c) ≡ ℤ.- c
        e c = solve! ℤCommRing

    gauss : (m : ℕ) → (H m c ≡ ∏ m (λ j → 1r + pow (c ℤ.· pos (suc j))))
                    × (H m (ℤ.- c) ≡ pow (ℤ.- (c ℤ.· pos m)) · H m c)
    gauss zero = H0 c , H0 (ℤ.- c) ∙ sym (cong₂ _·_ neg0 (H0 c) ∙ ·IdL 1r)
    gauss (suc m) = plus , minus
      where
      A : ⟨ R ⟩
      A = H m c
      ih₁ : H m c ≡ ∏ m (λ j → 1r + pow (c ℤ.· pos (suc j)))
      ih₁ = fst (gauss m)
      ih₂ : H m (ℤ.- c) ≡ pow (ℤ.- (c ℤ.· pos m)) · H m c
      ih₂ = snd (gauss m)

      e₁ : ∀ c m u → (c ℤ.· u ℤ.+ (c ℤ.+ c) ℤ.· m) ℤ.+ ℤ.- (c ℤ.· m) ≡ c ℤ.· (m ℤ.+ u)
      e₁ c m u = solve! ℤCommRing
      e₂ : ∀ c m u → ℤ.- (u ℤ.· c) ℤ.+ ℤ.- (c ℤ.· m) ≡ ℤ.- (c ℤ.· (m ℤ.+ u))
      e₂ c m u = solve! ℤCommRing

      -- ζ^(c + a m) ζ^(-c m) = ζ^(c (m+1))
      p-step : pow (c ℤ.+ a ℤ.· pos m) · pow (ℤ.- (c ℤ.· pos m)) ≡ pow (c ℤ.· pos (suc m))
      p-step = sym (pow-+ (c ℤ.+ a ℤ.· pos m) (ℤ.- (c ℤ.· pos m)))
        ∙ pow-cong (cong (λ z → (z ℤ.+ a ℤ.· pos m) ℤ.+ ℤ.- (c ℤ.· pos m)) (sym (ℤ.·IdR c))
                    ∙ cong (λ b → (c ℤ.· pos 1 ℤ.+ b ℤ.· pos m) ℤ.+ ℤ.- (c ℤ.· pos m)) a≡2c
                    ∙ e₁ c (pos m) (pos 1))

      plus : H (suc m) c ≡ ∏ (suc m) (λ j → 1r + pow (c ℤ.· pos (suc j)))
      plus = H-pascal₂ m c
        ∙ cong (λ y → A + pow (c ℤ.+ a ℤ.· pos m) · y) (cong (H m) up ∙ ih₂)
        ∙ cong (A +_) (·Assoc _ _ _ ∙ cong (_· A) p-step)
        ∙ r A (pow (c ℤ.· pos (suc m)))
        ∙ cong (_· (1r + pow (c ℤ.· pos (suc m)))) ih₁
        where
        r : ∀ x p → x + p · x ≡ x · (1r + p)
        r x p = solve! R

      minus : H (suc m) (ℤ.- c) ≡ pow (ℤ.- (c ℤ.· pos (suc m))) · H (suc m) c
      minus = H-pascal₁ m (ℤ.- c)
        ∙ cong₂ (λ y z → pow (ℤ.- c) · y + z) ih₂ (cong (H m) down)
        ∙ cong (_+ A) (·Assoc _ _ _ ∙ cong (_· A) (sym (pow-+ (ℤ.- c) (ℤ.- (c ℤ.· pos m))) ∙ pow-cong (e₂ c (pos m) (pos 1))))
        ∙ r (pow (ℤ.- (c ℤ.· pos (suc m)))) (pow (c ℤ.· pos (suc m))) A
            (·Comm _ _ ∙ pow-neg (c ℤ.· pos (suc m)))
        ∙ cong (pow (ℤ.- (c ℤ.· pos (suc m))) ·_)
            (sym (H-pascal₂ m c
                  ∙ cong (λ y → A + pow (c ℤ.+ a ℤ.· pos m) · y) (cong (H m) up ∙ ih₂)
                  ∙ cong (A +_) (·Assoc _ _ _ ∙ cong (_· A) p-step)))
        where
        r : ∀ q p x → q · p ≡ 1r → q · x + x ≡ q · (x + p · x)
        r q p x qp = sym (cong (λ z → q · x + z · x) qp ∙ cong (q · x +_) (·IdL x))
          ∙ s q p x
          where
          s : ∀ q p x → q · x + (q · p) · x ≡ q · (x + p · x)
          s q p x = solve! R

    -- THEOREM (Gauss).  Σ_{k≤m} B m k s^k = ∏_{j=1}^{m} (1 + s^j)  with s = ζ^c, x = s².
    gauss-H : (m : ℕ) → H m c ≡ ∏ m (λ j → 1r + pow (c ℤ.· pos (suc j)))
    gauss-H m = fst (gauss m)

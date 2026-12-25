{-
Prop. 3.38 of Sati and Schreiber (arXiv:2505.22144) for EVERY even K.

Braids.SatiSchreiber checks the claims for K = 2, 4, 6, 12 by computing.  Here they
are proved for all even K at once, by the paper's Fourier argument.

THE SETTING.  R is any commutative ring and ζ an invertible element with

    ζ^(2K) = 1                                          (ζᴹ)
    Σ_{i<K} ζ^(2ij) = 0   for 0 < j < K                 (orth)

In the complex numbers ζ = exp(πi/K) has both properties, so the theorems hold
there.  K = 2h is even.

THE OPERATORS act on vectors f : ℤ → R of period K (the coefficients of
|0⟩ … |K-1⟩), with S̃ = √K Ŝ and T̃ = c T̂:

    (U f) n = ζ^(2n) f n                 (V f) n = f (n - 1)
    (S f) m = Σₙ ζ^(2mn) f n             (T f) n = ζ^(n²) f n
    (S̄ f) m = Σₙ ζ^(-2mn) f n            (T̄ f) n = ζ^(-n²) f n

S̄ and T̄ are the complex conjugates of S and T when |ζ| = 1.  G = Σₙ ζ^(n²) is the
Gauss sum.

THE THEOREMS, for every periodic f:

    SS     S² f = K · (f ∘ negation)                  so Ŝ² is |n⟩ ↦ |-n⟩
    S⁴     S⁴ f = K² f                                Ŝ⁴ = 1
    S²TS   S²(TS) = (TS)S²
    STS    STS = G · T̄ S̄ T̄
    TS³    (TS)³ f = G K f                            (T̂Ŝ)³ = 1 when c³ √K = G
    S̄S     S̄ S f = K f                               Ŝ is unitary
    T̄T     T̄ T f = f                                 T̂ is unitary
    UV     UV = ζ² VU
    U^K, V^K = 1
    VSU    V S U = S                                  ŜU = V⁻¹Ŝ
    US     U S = S V
    UT     U T = T U
    ζVUT   ζ V U T = T V

The relation (T̂Ŝ)³ = 1 holds with the paper's normalization (98), c³ = G/√K.
Braids.GaussSum proves the value G = √K · exp(πi/4) of the Gauss sum for every
even K, with its sign, so the paper's choice c = exp(πi/12) satisfies (98)
(TS³-normalized there).  Braids.SatiSchreiber also checks that value by
computation for K = 2, 4, 6, 12.

A note on the proofs.  Each equation of exponents is proved by the ring solver
with every number written as a variable, then used with the number put in:
Agda simplifies  x + 1  to  sucℤ x  before the solver sees it.
-}
module Braids.TorusAllK where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Structure
open import Cubical.Data.Nat as ℕ using (ℕ ; zero ; suc)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.Data.Int as ℤ using (ℤ ; pos ; negsuc ; pos+ ; pos0+)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Instances.Int using (ℤCommRing)
open import Cubical.Tactics.CommRingSolver

open import Braids.RootsOfUnity

-- ---------------------------------------------------------------------------
-- Steps used by both parts
-- ---------------------------------------------------------------------------

module Steps (R : CommRing ℓ-zero) (open CommRingStr (snd R))
  (ζ ζ' : ⟨ R ⟩) (ζζ' : ζ · ζ' ≡ 1r) where
  open RootsOfUnity R
  open Power ζ ζ' ζζ'

  iter : ℕ → (Vec → Vec) → Vec → Vec
  iter zero A f = f
  iter (suc k) A f = A (iter k A f)

  pp : (a b : ℤ) (x : ⟨ R ⟩) → pow a · (pow b · x) ≡ pow (a ℤ.+ b) · x
  pp a b x = ·Assoc _ _ _ ∙ cong (_· x) (sym (pow-+ a b))

  pp3 : (a b c : ℤ) (x : ⟨ R ⟩) → pow a · (pow b · (pow c · x)) ≡ pow (a ℤ.+ (b ℤ.+ c)) · x
  pp3 a b c x = cong (pow a ·_) (pp b c x) ∙ pp a (b ℤ.+ c) x

  cancel : (a : ℤ) (x : ⟨ R ⟩) → pow (ℤ.- a) · (pow a · x) ≡ x
  cancel a x = ·Assoc _ _ _ ∙ cong (_· x) (·Comm _ _ ∙ pow-neg a) ∙ ·IdL x

  -- Shifting k times moves the argument by k.
  iter-shift : (f : Vec) (k : ℕ) (y : ℤ) → iter k (λ g n → g (n ℤ.- pos 1)) f y ≡ f (y ℤ.- pos k)
  iter-shift f zero y = refl
  iter-shift f (suc k) y = iter-shift f k (y ℤ.- pos 1)
    ∙ cong f (step y (pos 1) (pos k) ∙ cong (λ z → y ℤ.- z) (sym (pos+ 1 k)))
    where
    step : ∀ n u k → (n ℤ.- u) ℤ.- k ≡ n ℤ.- (u ℤ.+ k)
    step n u k = solve! ℤCommRing

module Torus (R : CommRing ℓ-zero) (open CommRingStr (snd R))
  (h : ℕ) (ζ ζ' : ⟨ R ⟩) (ζζ' : ζ · ζ' ≡ 1r) where
  open RootsOfUnity R
  open Power ζ ζ' ζζ'
  open Steps R ζ ζ' ζζ'

  K : ℕ
  K = h ℕ.+ h

  Kz H : ℤ
  Kz = pos K
  H = pos h

  K-even : Kz ≡ H ℤ.+ H
  K-even = pos+ h h

  dbl : ℤ → ℤ
  dbl x = x ℤ.+ x

  M : ℤ
  M = dbl Kz

  -- -------------------------------------------------------------------------
  -- The operators
  -- -------------------------------------------------------------------------

  U V S S̄ T T̄ : Vec → Vec
  U f n = pow (dbl n) · f n
  V f n = f (n ℤ.- pos 1)
  S f m = sum K (λ n → pow (dbl m ℤ.· n) · f n)
  S̄ f m = sum K (λ n → pow (ℤ.- (dbl m ℤ.· n)) · f n)
  T f n = pow (n ℤ.· n) · f n
  T̄ f n = pow (ℤ.- (n ℤ.· n)) · f n

  G : ⟨ R ⟩
  G = sum K (λ n → pow (n ℤ.· n))

  module _ (ζᴹ : pow M ≡ 1r)
    (orth : ∀ j → 0 < j → j < K → sum K (λ i → pow (dbl i ℤ.· pos j)) ≡ 0r) where

    private
      per : (a b t : ℤ) → a ≡ b ℤ.+ M ℤ.· t → pow a ≡ pow b
      per a b t e = pow-cong e ∙ period M ζᴹ b t

      -- The sum over i of ζ^(2ix).  It is K at 0 and 0 at 0 < x < K.
      O : Vec
      O x = sum K (λ i → pow (dbl i ℤ.· x))

      O-per : ∀ x → O (x ℤ.+ Kz) ≡ O x
      O-per x = sum-ext K λ i → per _ _ i (e i x Kz)
        where
        e : ∀ i x k → (i ℤ.+ i) ℤ.· (x ℤ.+ k) ≡ (i ℤ.+ i) ℤ.· x ℤ.+ (k ℤ.+ k) ℤ.· i
        e i x k = solve! ℤCommRing

      O-0 : O (pos 0) ≡ nat K
      O-0 = sum-ext K (λ i → pow-cong (ℤ.·AnnihilR (dbl i))) ∙ sum-1 K

      re-shift : ∀ n m k → (n ℤ.+ k) ℤ.+ m ≡ (n ℤ.+ m) ℤ.+ k
      re-shift n m k = solve! ℤCommRing

      back : ∀ n m → (n ℤ.+ (ℤ.- m)) ℤ.+ m ≡ n
      back n m = solve! ℤCommRing

      back' : ∀ n m → (n ℤ.+ m) ℤ.+ (ℤ.- m) ≡ n
      back' n m = solve! ℤCommRing

    -- -----------------------------------------------------------------------
    -- Periodic vectors stay periodic
    -- -----------------------------------------------------------------------

    S-per : (f : Vec) → Periodic K (S f)
    S-per f m = sum-ext K λ n → cong (_· f n) (per _ _ n (e m Kz n))
      where
      e : ∀ m k n → ((m ℤ.+ k) ℤ.+ (m ℤ.+ k)) ℤ.· n ≡ (m ℤ.+ m) ℤ.· n ℤ.+ (k ℤ.+ k) ℤ.· n
      e m k n = solve! ℤCommRing

    S̄-per : (f : Vec) → Periodic K (S̄ f)
    S̄-per f m = sum-ext K λ n → cong (_· f n) (per _ _ (ℤ.- n) (e m Kz n))
      where
      e : ∀ m k n → ℤ.- (((m ℤ.+ k) ℤ.+ (m ℤ.+ k)) ℤ.· n) ≡ ℤ.- ((m ℤ.+ m) ℤ.· n) ℤ.+ (k ℤ.+ k) ℤ.· (ℤ.- n)
      e m k n = solve! ℤCommRing

    square-per : ∀ j → pow ((j ℤ.+ Kz) ℤ.· (j ℤ.+ Kz)) ≡ pow (j ℤ.· j)
    square-per j = per _ _ (j ℤ.+ H)
      (cong (λ k → (j ℤ.+ k) ℤ.· (j ℤ.+ k)) K-even ∙ e j H
       ∙ cong (λ k → j ℤ.· j ℤ.+ dbl k ℤ.· (j ℤ.+ H)) (sym K-even))
      where
      e : ∀ j h → (j ℤ.+ (h ℤ.+ h)) ℤ.· (j ℤ.+ (h ℤ.+ h))
                ≡ j ℤ.· j ℤ.+ ((h ℤ.+ h) ℤ.+ (h ℤ.+ h)) ℤ.· (j ℤ.+ h)
      e j h = solve! ℤCommRing

    T-per : (f : Vec) → Periodic K f → Periodic K (T f)
    T-per f p n = cong₂ _·_ (square-per n) (p n)

    -- -----------------------------------------------------------------------
    -- S² and S̄ S
    -- -----------------------------------------------------------------------

    SS : (f : Vec) → Periodic K f → ∀ m → S (S f) m ≡ nat K · f (ℤ.- m)
    SS f p m =
      sum-ext K (λ j → sum-scale K (pow (dbl m ℤ.· j)) _)
      ∙ sum-swap K K _
      ∙ sum-ext K (λ n → sum-ext K (λ j → inner n j) ∙ sym (sum-scale K (f n) _))
      ∙ sym (sum-shift K F Fp (ℤ.- m))
      ∙ sum-ext K (λ n → cong (f (n ℤ.+ (ℤ.- m)) ·_) (cong O (back n m)))
      ∙ sum-select K O O-0 orth (λ n → f (n ℤ.+ (ℤ.- m)))
      ∙ cong (λ x → nat K · f x) (sym (pos0+ (ℤ.- m)))
      where
      F : Vec
      F n = f n · O (n ℤ.+ m)

      Fp : Periodic K F
      Fp n = cong₂ _·_ (p n) (cong O (re-shift n m Kz) ∙ O-per (n ℤ.+ m))

      e : ∀ m j n → (m ℤ.+ m) ℤ.· j ℤ.+ (j ℤ.+ j) ℤ.· n ≡ (j ℤ.+ j) ℤ.· (n ℤ.+ m)
      e m j n = solve! ℤCommRing

      inner : ∀ n j → pow (dbl m ℤ.· j) · (pow (dbl j ℤ.· n) · f n) ≡ f n · pow (dbl j ℤ.· (n ℤ.+ m))
      inner n j = pp (dbl m ℤ.· j) (dbl j ℤ.· n) (f n) ∙ ·Comm _ _ ∙ cong (f n ·_) (pow-cong (e m j n))

    S̄S : (f : Vec) → Periodic K f → ∀ m → S̄ (S f) m ≡ nat K · f m
    S̄S f p m =
      sum-ext K (λ j → sum-scale K (pow (ℤ.- (dbl m ℤ.· j))) _)
      ∙ sum-swap K K _
      ∙ sum-ext K (λ n → sum-ext K (λ j → inner n j) ∙ sym (sum-scale K (f n) _))
      ∙ sym (sum-shift K F Fp m)
      ∙ sum-ext K (λ n → cong (f (n ℤ.+ m) ·_) (cong O (back' n m)))
      ∙ sum-select K O O-0 orth (λ n → f (n ℤ.+ m))
      ∙ cong (λ x → nat K · f x) (sym (pos0+ m))
      where
      F : Vec
      F n = f n · O (n ℤ.+ (ℤ.- m))

      Fp : Periodic K F
      Fp n = cong₂ _·_ (p n) (cong O (re-shift n (ℤ.- m) Kz) ∙ O-per (n ℤ.+ (ℤ.- m)))

      e : ∀ m j n → ℤ.- ((m ℤ.+ m) ℤ.· j) ℤ.+ (j ℤ.+ j) ℤ.· n ≡ (j ℤ.+ j) ℤ.· (n ℤ.+ (ℤ.- m))
      e m j n = solve! ℤCommRing

      inner : ∀ n j → pow (ℤ.- (dbl m ℤ.· j)) · (pow (dbl j ℤ.· n) · f n)
        ≡ f n · pow (dbl j ℤ.· (n ℤ.+ (ℤ.- m)))
      inner n j = pp (ℤ.- (dbl m ℤ.· j)) (dbl j ℤ.· n) (f n) ∙ ·Comm _ _ ∙ cong (f n ·_) (pow-cong (e m j n))

    S⁴ : (f : Vec) → Periodic K f → ∀ m → S (S (S (S f))) m ≡ nat K · (nat K · f m)
    S⁴ f p m = SS (S (S f)) (S-per (S f)) m
      ∙ cong (nat K ·_) (SS f p (ℤ.- m) ∙ cong (λ x → nat K · f x) (neg-neg m))
      where
      neg-neg : ∀ m → ℤ.- (ℤ.- m) ≡ m
      neg-neg m = solve! ℤCommRing

    S²TS : (f : Vec) → Periodic K f → ∀ m → S (S (T (S f))) m ≡ T (S (S (S f))) m
    S²TS f p m = SS (T (S f)) (T-per (S f) (S-per f)) m
      ∙ cong (λ e → nat K · (pow e · S f (ℤ.- m))) (sq m)
      ∙ swap _ _ _
      ∙ cong (pow (m ℤ.· m) ·_) (sym (SS (S f) (S-per f) m))
      where
      sq : ∀ m → (ℤ.- m) ℤ.· (ℤ.- m) ≡ m ℤ.· m
      sq m = solve! ℤCommRing
      swap : ∀ a b c → a · (b · c) ≡ b · (a · c)
      swap a b c = solve! R

    -- -----------------------------------------------------------------------
    -- STS and (TS)³
    -- -----------------------------------------------------------------------

    STS : (f : Vec) → Periodic K f → ∀ m → S (T (S f)) m ≡ G · T̄ (S̄ (T̄ f)) m
    STS f p m = left ∙ sym right
      where
      c : ℤ → ℤ
      c n = n ℤ.+ m

      X : Vec
      X n = (f n · pow (ℤ.- (c n ℤ.· c n))) · G

      e₁ : ∀ m j n → (m ℤ.+ m) ℤ.· j ℤ.+ (j ℤ.· j ℤ.+ (j ℤ.+ j) ℤ.· n)
        ≡ ℤ.- ((n ℤ.+ m) ℤ.· (n ℤ.+ m)) ℤ.+ (j ℤ.+ (n ℤ.+ m)) ℤ.· (j ℤ.+ (n ℤ.+ m))
      e₁ m j n = solve! ℤCommRing

      inner₁ : ∀ n j → pow (dbl m ℤ.· j) · (pow (j ℤ.· j) · (pow (dbl j ℤ.· n) · f n))
        ≡ (f n · pow (ℤ.- (c n ℤ.· c n))) · pow ((j ℤ.+ c n) ℤ.· (j ℤ.+ c n))
      inner₁ n j = pp3 (dbl m ℤ.· j) (j ℤ.· j) (dbl j ℤ.· n) (f n)
        ∙ cong (_· f n) (pow-cong (e₁ m j n) ∙ pow-+ (ℤ.- (c n ℤ.· c n)) ((j ℤ.+ c n) ℤ.· (j ℤ.+ c n)))
        ∙ r (pow (ℤ.- (c n ℤ.· c n))) (pow ((j ℤ.+ c n) ℤ.· (j ℤ.+ c n))) (f n)
        where
        r : ∀ a b x → (a · b) · x ≡ (x · a) · b
        r a b x = solve! R

      F₁ : ℤ → ℤ → ⟨ R ⟩
      F₁ j n = pow (dbl m ℤ.· j) · (pow (j ℤ.· j) · (pow (dbl j ℤ.· n) · f n))

      left : S (T (S f)) m ≡ sum K X
      left =
        sum-ext K (λ j → cong (pow (dbl m ℤ.· j) ·_)
                           (sum-scale K (pow (j ℤ.· j)) (λ n → pow (dbl j ℤ.· n) · f n))
                         ∙ sum-scale K (pow (dbl m ℤ.· j)) (λ n → pow (j ℤ.· j) · (pow (dbl j ℤ.· n) · f n)))
        ∙ sum-swap K K F₁
        ∙ sum-ext K (λ n → sum-ext K (λ j → inner₁ n j)
                         ∙ sym (sum-scale K (f n · pow (ℤ.- (c n ℤ.· c n)))
                                 (λ j → pow ((j ℤ.+ c n) ℤ.· (j ℤ.+ c n))))
                         ∙ cong ((f n · pow (ℤ.- (c n ℤ.· c n))) ·_)
                             (sum-shift K (λ j → pow (j ℤ.· j)) square-per (c n)))

      e₂ : ∀ m n → ℤ.- (m ℤ.· m) ℤ.+ (ℤ.- ((m ℤ.+ m) ℤ.· n) ℤ.+ ℤ.- (n ℤ.· n))
        ≡ ℤ.- ((n ℤ.+ m) ℤ.· (n ℤ.+ m))
      e₂ m n = solve! ℤCommRing

      inner₂ : ∀ n → G · (pow (ℤ.- (m ℤ.· m)) · (pow (ℤ.- (dbl m ℤ.· n)) · (pow (ℤ.- (n ℤ.· n)) · f n)))
        ≡ X n
      inner₂ n = cong (G ·_) (pp3 (ℤ.- (m ℤ.· m)) (ℤ.- (dbl m ℤ.· n)) (ℤ.- (n ℤ.· n)) (f n)
                    ∙ cong (_· f n) (pow-cong (e₂ m n)))
        ∙ r G (pow (ℤ.- (c n ℤ.· c n))) (f n)
        where
        r : ∀ g a x → g · (a · x) ≡ (x · a) · g
        r g a x = solve! R

      right : G · T̄ (S̄ (T̄ f)) m ≡ sum K X
      right =
        cong (G ·_) (sum-scale K (pow (ℤ.- (m ℤ.· m))) _)
        ∙ sum-scale K G _
        ∙ sum-ext K inner₂

    TS³ : (f : Vec) → Periodic K f → ∀ m → T (S (T (S (T (S f))))) m ≡ G · (nat K · f m)
    TS³ f p m =
      cong (pow (m ℤ.· m) ·_) (STS x xp m)
      ∙ r (pow (m ℤ.· m)) G (T̄ (S̄ (T̄ x)) m) ∙ cong (G ·_) (cancel' (m ℤ.· m) (S̄ (T̄ x) m))
      ∙ cong (λ y → G · S̄ y m) (funExt λ n → cancel (n ℤ.· n) (S f n))
      ∙ cong (G ·_) (S̄S f p m)
      where
      x : Vec
      x = T (S f)

      xp : Periodic K x
      xp = T-per (S f) (S-per f)

      r : ∀ a g y → a · (g · y) ≡ g · (a · y)
      r a g y = solve! R

      cancel' : (a : ℤ) (y : ⟨ R ⟩) → pow a · (pow (ℤ.- a) · y) ≡ y
      cancel' a y = ·Assoc _ _ _ ∙ cong (_· y) (pow-neg a) ∙ ·IdL y

    T̄T : (f : Vec) → ∀ n → T̄ (T f) n ≡ f n
    T̄T f n = cancel (n ℤ.· n) (f n)

    -- -----------------------------------------------------------------------
    -- U and V
    -- -----------------------------------------------------------------------

    UV : (f : Vec) → ∀ n → U (V f) n ≡ pow (dbl (pos 1)) · V (U f) n
    UV f n = cong (_· f (n ℤ.- pos 1)) (pow-cong (sym (e n (pos 1)))) ∙ sym (pp (dbl (pos 1)) (dbl (n ℤ.- pos 1)) (f (n ℤ.- pos 1)))
      where
      e : ∀ n u → (u ℤ.+ u) ℤ.+ ((n ℤ.- u) ℤ.+ (n ℤ.- u)) ≡ n ℤ.+ n
      e n u = solve! ℤCommRing

    U^K : (f : Vec) → ∀ n → iter K U f n ≡ f n
    U^K f n = iterU K ∙ cong (_· f n) (per _ (pos 0) n (e n Kz ∙ pos0+ _)) ∙ ·IdL (f n)
      where
      e : ∀ n k → (n ℤ.+ n) ℤ.· k ≡ (k ℤ.+ k) ℤ.· n
      e n k = solve! ℤCommRing

      step : ∀ a k u → u ℤ.· a ℤ.+ a ℤ.· k ≡ a ℤ.· (u ℤ.+ k)
      step a k u = solve! ℤCommRing

      iterU : (k : ℕ) → iter k U f n ≡ pow (dbl n ℤ.· pos k) · f n
      iterU zero = sym (cong (_· f n) (pow-cong (ℤ.·AnnihilR (dbl n))) ∙ ·IdL (f n))
      iterU (suc k) = cong (pow (dbl n) ·_) (iterU k) ∙ pp (dbl n) (dbl n ℤ.· pos k) (f n)
        ∙ cong (_· f n) (pow-cong (step (dbl n) (pos k) (pos 1) ∙ cong (dbl n ℤ.·_) (sym (pos+ 1 k))))

    V^K : (f : Vec) → Periodic K f → ∀ n → iter K V f n ≡ f n
    V^K f p n = iter-shift f K n ∙ sym (p (n ℤ.- Kz)) ∙ cong f (e n Kz)
      where
      e : ∀ n k → (n ℤ.- k) ℤ.+ k ≡ n
      e n k = solve! ℤCommRing

    VSU : (f : Vec) → ∀ m → V (S (U f)) m ≡ S f m
    VSU f m = sum-ext K λ n → pp (dbl (m ℤ.- pos 1) ℤ.· n) (dbl n) (f n) ∙ cong (_· f n) (pow-cong (e m n (pos 1)))
      where
      e : ∀ m n u → ((m ℤ.- u) ℤ.+ (m ℤ.- u)) ℤ.· n ℤ.+ (u ℤ.· n ℤ.+ u ℤ.· n) ≡ (m ℤ.+ m) ℤ.· n
      e m n u = solve! ℤCommRing

    US : (f : Vec) → Periodic K f → ∀ m → U (S f) m ≡ S (V f) m
    US f p m =
      sum-scale K (pow (dbl m)) _
      ∙ sum-ext K (λ n → pp (dbl m) (dbl m ℤ.· n) (f n) ∙ cong₂ _·_ (pow-cong (e₁ m n (pos 1))) (cong f (sym (e₂ n (pos 1)))))
      ∙ sum-shift K F Fp (pos 1)
      where
      F : Vec
      F n = pow (dbl m ℤ.· n) · f (n ℤ.- pos 1)

      e₁ : ∀ m n u → u ℤ.· (m ℤ.+ m) ℤ.+ (m ℤ.+ m) ℤ.· n ≡ (m ℤ.+ m) ℤ.· (n ℤ.+ u)
      e₁ m n u = solve! ℤCommRing

      e₂ : ∀ n u → (n ℤ.+ u) ℤ.- u ≡ n
      e₂ n u = solve! ℤCommRing

      e₃ : ∀ m n k → (m ℤ.+ m) ℤ.· (n ℤ.+ k) ≡ (m ℤ.+ m) ℤ.· n ℤ.+ (k ℤ.+ k) ℤ.· m
      e₃ m n k = solve! ℤCommRing

      e₄ : ∀ n k u → (n ℤ.+ k) ℤ.- u ≡ (n ℤ.- u) ℤ.+ k
      e₄ n k u = solve! ℤCommRing

      Fp : Periodic K F
      Fp n = cong₂ _·_ (per _ _ m (e₃ m n Kz)) (cong f (e₄ n Kz (pos 1)) ∙ p (n ℤ.- pos 1))

    UT : (f : Vec) → ∀ n → U (T f) n ≡ T (U f) n
    UT f n = ·Assoc _ _ _ ∙ cong (_· f n) (·Comm _ _) ∙ sym (·Assoc _ _ _)

    ζVUT : (f : Vec) → ∀ n → pow (pos 1) · V (U (T f)) n ≡ T (V f) n
    ζVUT f n = pp3 (pos 1) (dbl (n ℤ.- pos 1)) ((n ℤ.- pos 1) ℤ.· (n ℤ.- pos 1)) (f (n ℤ.- pos 1)) ∙ cong (_· f (n ℤ.- pos 1)) (pow-cong (e n (pos 1)))
      where
      e : ∀ n u → u ℤ.· u ℤ.+ ((u ℤ.· (n ℤ.- u) ℤ.+ u ℤ.· (n ℤ.- u)) ℤ.+ (n ℤ.- u) ℤ.· (n ℤ.- u)) ≡ n ℤ.· n
      e n u = solve! ℤCommRing

-- ---------------------------------------------------------------------------
-- Prop. 3.43: the torus with aa-spin structure, for every K
-- ---------------------------------------------------------------------------

{-
Here η is a square root of the paper's ξ = exp(πi p̃/K), so η = exp(πi p̃/2K) in
the complex numbers, and the spin s is any integer (the paper uses s = 0, 1).
Write a n = 2n + s.  The hypotheses are

    η^(4K) = 1                                          (ηᴹ)
    Σ_{i<K} η^(4ij) = 0   for 0 < j < K                 (orth)

and in ℂ the second holds when p̃ and K are coprime.  The vectors are
twisted:  f (n + K) = σ f n  with  σ = η^(2Ks),  which is (-1)^s in ℂ.  With
Ŝ = S/√K and Q dropping the paper's scalar exp(-πi/6):

    (U f) n = η^(2 a n) f n              (V f) n = f (n - 1)
    (S f) m = Σₙ η^(a n · a m) f n       (Q f) n = η^(a n · a n) f n
    (S̄ f) m = Σₙ η^(-a n · a m) f n      (Q̄ f) n = η^(-a n · a n) f n

THE THEOREMS, for every twisted f:

    SS     S² f m = K f (-(m + s))             the formula for Ŝ²
    S⁴     S⁴ = K²                             Ŝ⁴ = 1
    S²Q    S² Q = Q S²
    VSU    V S U = S                           ŜU = V⁻¹Ŝ
    US     U S = S V                           ŜV = UŜ
    QU     Q U = U Q
    QV     Q V = η^(-4) U² V Q                 QV = ξ⁻² U²VQ
    UV     U V = η⁴ V U                        UV = ξ² VU
    U^K    U^K = σ                             U^K = (-1)^s
    V^K    V^K = σ                             V^K = (-1)^s
    S̄S     S̄ S = K                             Ŝ is unitary
    Q̄Q     Q̄ Q = 1                             Q is unitary

and S, Q and V send twisted vectors to twisted vectors.
-}
module Torus-aa (R : CommRing ℓ-zero) (open CommRingStr (snd R))
  (K : ℕ) (s : ℤ) (η η' : ⟨ R ⟩) (ηη' : η · η' ≡ 1r) where
  open RootsOfUnity R
  open Power η η' ηη'
  open Steps R η η' ηη'

  Kz : ℤ
  Kz = pos K

  dbl : ℤ → ℤ
  dbl x = x ℤ.+ x

  a : ℤ → ℤ
  a n = dbl n ℤ.+ s

  M : ℤ
  M = dbl (dbl Kz)

  σ : ⟨ R ⟩
  σ = pow (dbl Kz ℤ.· s)

  U V S S̄ Q Q̄ : Vec → Vec
  U f n = pow (dbl (a n)) · f n
  V f n = f (n ℤ.- pos 1)
  S f m = sum K (λ n → pow (a n ℤ.· a m) · f n)
  S̄ f m = sum K (λ n → pow (ℤ.- (a n ℤ.· a m)) · f n)
  Q f n = pow (a n ℤ.· a n) · f n
  Q̄ f n = pow (ℤ.- (a n ℤ.· a n)) · f n

  Twisted : Vec → Type
  Twisted f = ∀ n → f (n ℤ.+ Kz) ≡ σ · f n

  module _ (ηᴹ : pow M ≡ 1r)
    (orth : ∀ j → 0 < j → j < K → sum K (λ i → pow (dbl (dbl i) ℤ.· pos j)) ≡ 0r) where

    private
      per : (x y t : ℤ) → x ≡ y ℤ.+ M ℤ.· t → pow x ≡ pow y
      per x y t e = pow-cong e ∙ period M ηᴹ y t

      O : Vec
      O x = sum K (λ i → pow (dbl (dbl i) ℤ.· x))

      O-per : ∀ x → O (x ℤ.+ Kz) ≡ O x
      O-per x = sum-ext K λ i → per _ _ i (e i x Kz)
        where
        e : ∀ i x k → ((i ℤ.+ i) ℤ.+ (i ℤ.+ i)) ℤ.· (x ℤ.+ k)
                    ≡ ((i ℤ.+ i) ℤ.+ (i ℤ.+ i)) ℤ.· x ℤ.+ ((k ℤ.+ k) ℤ.+ (k ℤ.+ k)) ℤ.· i
        e i x k = solve! ℤCommRing

      O-0 : O (pos 0) ≡ nat K
      O-0 = sum-ext K (λ i → pow-cong (ℤ.·AnnihilR (dbl (dbl i)))) ∙ sum-1 K

      re-shift : ∀ n m k → (n ℤ.+ k) ℤ.+ m ≡ (n ℤ.+ m) ℤ.+ k
      re-shift n m k = solve! ℤCommRing

      back : ∀ n m → (n ℤ.+ (ℤ.- m)) ℤ.+ m ≡ n
      back n m = solve! ℤCommRing

      neg-neg : ∀ m → ℤ.- (ℤ.- m) ≡ m
      neg-neg m = solve! ℤCommRing

      swap : ∀ x y z → x · (y · z) ≡ y · (x · z)
      swap x y z = solve! R

    σσ : σ · σ ≡ 1r
    σσ = sym (pow-+ (dbl Kz ℤ.· s) (dbl Kz ℤ.· s)) ∙ per _ (pos 0) s (e Kz s ∙ pos0+ _)
      where
      e : ∀ k s → (k ℤ.+ k) ℤ.· s ℤ.+ (k ℤ.+ k) ℤ.· s ≡ ((k ℤ.+ k) ℤ.+ (k ℤ.+ k)) ℤ.· s
      e k s = solve! ℤCommRing

    -- -----------------------------------------------------------------------
    -- Twisted vectors stay twisted
    -- -----------------------------------------------------------------------

    S-tw : (f : Vec) → Twisted (S f)
    S-tw f m =
      sum-ext K (λ n → cong (_· f n) (per _ _ n (e m n Kz s))
                       ∙ sym (pp (dbl Kz ℤ.· s) (a n ℤ.· a m) (f n)))
      ∙ sym (sum-scale K σ (λ n → pow (a n ℤ.· a m) · f n))
      where
      e : ∀ m n k s → ((n ℤ.+ n) ℤ.+ s) ℤ.· (((m ℤ.+ k) ℤ.+ (m ℤ.+ k)) ℤ.+ s)
        ≡ ((k ℤ.+ k) ℤ.· s ℤ.+ ((n ℤ.+ n) ℤ.+ s) ℤ.· ((m ℤ.+ m) ℤ.+ s))
          ℤ.+ ((k ℤ.+ k) ℤ.+ (k ℤ.+ k)) ℤ.· n
      e m n k s = solve! ℤCommRing

    Q-tw : (f : Vec) → Twisted f → Twisted (Q f)
    Q-tw f ft n =
      cong (pow (a (n ℤ.+ Kz) ℤ.· a (n ℤ.+ Kz)) ·_) (ft n)
      ∙ pp (a (n ℤ.+ Kz) ℤ.· a (n ℤ.+ Kz)) (dbl Kz ℤ.· s) (f n)
      ∙ cong (_· f n) (per _ _ (a n ℤ.+ Kz) (e n Kz s))
      ∙ sym (pp (dbl Kz ℤ.· s) (a n ℤ.· a n) (f n))
      where
      e : ∀ n k s → (((n ℤ.+ k) ℤ.+ (n ℤ.+ k)) ℤ.+ s) ℤ.· (((n ℤ.+ k) ℤ.+ (n ℤ.+ k)) ℤ.+ s)
                    ℤ.+ (k ℤ.+ k) ℤ.· s
        ≡ ((k ℤ.+ k) ℤ.· s ℤ.+ ((n ℤ.+ n) ℤ.+ s) ℤ.· ((n ℤ.+ n) ℤ.+ s))
          ℤ.+ ((k ℤ.+ k) ℤ.+ (k ℤ.+ k)) ℤ.· (((n ℤ.+ n) ℤ.+ s) ℤ.+ k)
      e n k s = solve! ℤCommRing

    V-tw : (f : Vec) → Twisted f → Twisted (V f)
    V-tw f ft n = cong f (e n Kz (pos 1)) ∙ ft (n ℤ.- pos 1)
      where
      e : ∀ n k u → (n ℤ.+ k) ℤ.- u ≡ (n ℤ.- u) ℤ.+ k
      e n k u = solve! ℤCommRing

    -- -----------------------------------------------------------------------
    -- S² and S̄ S
    -- -----------------------------------------------------------------------

    -- The sum over n of f n η^(2s(n+q)) O(n+q) picks out n = -q.
    private
      collapse : (q : ℤ) (f : Vec) → Twisted f
        → sum K (λ n → (f n · pow (dbl s ℤ.· (n ℤ.+ q))) · O (n ℤ.+ q)) ≡ nat K · f (ℤ.- q)
      collapse q f ft =
        sym (sum-shift K F Fp (ℤ.- q))
        ∙ sum-ext K (λ n → cong (λ x → (f (n ℤ.+ ℤ.- q) · pow (dbl s ℤ.· x)) · O x) (back n q))
        ∙ sum-select K O O-0 orth (λ n → f (n ℤ.+ ℤ.- q) · pow (dbl s ℤ.· n))
        ∙ cong (nat K ·_) (cong₂ _·_ (cong f (sym (pos0+ (ℤ.- q))))
                                     (pow-cong (ℤ.·AnnihilR (dbl s)))
                           ∙ ·IdR _)
        where
        F : Vec
        F n = (f n · pow (dbl s ℤ.· (n ℤ.+ q))) · O (n ℤ.+ q)

        e : ∀ n q s k → (k ℤ.+ k) ℤ.· s ℤ.+ (s ℤ.+ s) ℤ.· ((n ℤ.+ k) ℤ.+ q)
          ≡ (s ℤ.+ s) ℤ.· (n ℤ.+ q) ℤ.+ ((k ℤ.+ k) ℤ.+ (k ℤ.+ k)) ℤ.· s
        e n q s k = solve! ℤCommRing

        r : ∀ x y z → (x · y) · z ≡ y · (x · z)
        r x y z = solve! R

        Fp : Periodic K F
        Fp n = cong₂ _·_
          (cong (_· pow (dbl s ℤ.· ((n ℤ.+ Kz) ℤ.+ q))) (ft n)
           ∙ r σ (f n) (pow (dbl s ℤ.· ((n ℤ.+ Kz) ℤ.+ q)))
           ∙ cong (f n ·_) (sym (pow-+ (dbl Kz ℤ.· s) (dbl s ℤ.· ((n ℤ.+ Kz) ℤ.+ q)))
                            ∙ per _ _ s (e n q s Kz)))
          (cong O (re-shift n q Kz) ∙ O-per (n ℤ.+ q))

    SS : (f : Vec) → Twisted f → ∀ m → S (S f) m ≡ nat K · f (ℤ.- (m ℤ.+ s))
    SS f ft m =
      sum-ext K (λ j → sum-scale K (pow (a j ℤ.· a m)) (λ n → pow (a n ℤ.· a j) · f n))
      ∙ sum-swap K K (λ j n → pow (a j ℤ.· a m) · (pow (a n ℤ.· a j) · f n))
      ∙ sum-ext K (λ n → sum-ext K (λ j → inner n j)
          ∙ sym (sum-scale K (f n · pow (dbl s ℤ.· (n ℤ.+ q)))
                  (λ j → pow (dbl (dbl j) ℤ.· (n ℤ.+ q)))))
      ∙ collapse q f ft
      where
      q : ℤ
      q = m ℤ.+ s

      e : ∀ m n j s → ((j ℤ.+ j) ℤ.+ s) ℤ.· ((m ℤ.+ m) ℤ.+ s) ℤ.+ ((n ℤ.+ n) ℤ.+ s) ℤ.· ((j ℤ.+ j) ℤ.+ s)
        ≡ (s ℤ.+ s) ℤ.· (n ℤ.+ (m ℤ.+ s)) ℤ.+ ((j ℤ.+ j) ℤ.+ (j ℤ.+ j)) ℤ.· (n ℤ.+ (m ℤ.+ s))
      e m n j s = solve! ℤCommRing

      inner : ∀ n j → pow (a j ℤ.· a m) · (pow (a n ℤ.· a j) · f n)
        ≡ (f n · pow (dbl s ℤ.· (n ℤ.+ q))) · pow (dbl (dbl j) ℤ.· (n ℤ.+ q))
      inner n j = pp (a j ℤ.· a m) (a n ℤ.· a j) (f n)
        ∙ cong (_· f n) (pow-cong (e m n j s)
                         ∙ pow-+ (dbl s ℤ.· (n ℤ.+ q)) (dbl (dbl j) ℤ.· (n ℤ.+ q)))
        ∙ r (pow (dbl s ℤ.· (n ℤ.+ q))) (pow (dbl (dbl j) ℤ.· (n ℤ.+ q))) (f n)
        where
        r : ∀ x y z → (x · y) · z ≡ (z · x) · y
        r x y z = solve! R

    S̄S : (f : Vec) → Twisted f → ∀ m → S̄ (S f) m ≡ nat K · f m
    S̄S f ft m =
      sum-ext K (λ j → sum-scale K (pow (ℤ.- (a j ℤ.· a m))) (λ n → pow (a n ℤ.· a j) · f n))
      ∙ sum-swap K K (λ j n → pow (ℤ.- (a j ℤ.· a m)) · (pow (a n ℤ.· a j) · f n))
      ∙ sum-ext K (λ n → sum-ext K (λ j → inner n j)
          ∙ sym (sum-scale K (f n · pow (dbl s ℤ.· (n ℤ.+ q)))
                  (λ j → pow (dbl (dbl j) ℤ.· (n ℤ.+ q)))))
      ∙ collapse q f ft
      ∙ cong (λ x → nat K · f x) (neg-neg m)
      where
      q : ℤ
      q = ℤ.- m

      e : ∀ m n j s → ℤ.- (((j ℤ.+ j) ℤ.+ s) ℤ.· ((m ℤ.+ m) ℤ.+ s)) ℤ.+ ((n ℤ.+ n) ℤ.+ s) ℤ.· ((j ℤ.+ j) ℤ.+ s)
        ≡ (s ℤ.+ s) ℤ.· (n ℤ.+ ℤ.- m) ℤ.+ ((j ℤ.+ j) ℤ.+ (j ℤ.+ j)) ℤ.· (n ℤ.+ ℤ.- m)
      e m n j s = solve! ℤCommRing

      inner : ∀ n j → pow (ℤ.- (a j ℤ.· a m)) · (pow (a n ℤ.· a j) · f n)
        ≡ (f n · pow (dbl s ℤ.· (n ℤ.+ q))) · pow (dbl (dbl j) ℤ.· (n ℤ.+ q))
      inner n j = pp (ℤ.- (a j ℤ.· a m)) (a n ℤ.· a j) (f n)
        ∙ cong (_· f n) (pow-cong (e m n j s)
                         ∙ pow-+ (dbl s ℤ.· (n ℤ.+ q)) (dbl (dbl j) ℤ.· (n ℤ.+ q)))
        ∙ r (pow (dbl s ℤ.· (n ℤ.+ q))) (pow (dbl (dbl j) ℤ.· (n ℤ.+ q))) (f n)
        where
        r : ∀ x y z → (x · y) · z ≡ (z · x) · y
        r x y z = solve! R

    S⁴ : (f : Vec) → Twisted f → ∀ m → S (S (S (S f))) m ≡ nat K · (nat K · f m)
    S⁴ f ft m = SS (S (S f)) (S-tw (S f)) m
      ∙ cong (nat K ·_) (SS f ft (ℤ.- (m ℤ.+ s)) ∙ cong (λ x → nat K · f x) (e m s))
      where
      e : ∀ m s → ℤ.- (ℤ.- (m ℤ.+ s) ℤ.+ s) ≡ m
      e m s = solve! ℤCommRing

    S²Q : (f : Vec) → Twisted f → ∀ m → S (S (Q f)) m ≡ Q (S (S f)) m
    S²Q f ft m = SS (Q f) (Q-tw f ft) m
      ∙ cong (λ x → nat K · (pow x · f (ℤ.- (m ℤ.+ s)))) (e m s)
      ∙ swap (nat K) (pow (a m ℤ.· a m)) (f (ℤ.- (m ℤ.+ s)))
      ∙ cong (pow (a m ℤ.· a m) ·_) (sym (SS f ft m))
      where
      e : ∀ m s → ((ℤ.- (m ℤ.+ s) ℤ.+ ℤ.- (m ℤ.+ s)) ℤ.+ s) ℤ.· ((ℤ.- (m ℤ.+ s) ℤ.+ ℤ.- (m ℤ.+ s)) ℤ.+ s)
                ≡ ((m ℤ.+ m) ℤ.+ s) ℤ.· ((m ℤ.+ m) ℤ.+ s)
      e m s = solve! ℤCommRing

    -- -----------------------------------------------------------------------
    -- How S and Q act on U and V
    -- -----------------------------------------------------------------------

    VSU : (f : Vec) → ∀ m → V (S (U f)) m ≡ S f m
    VSU f m = sum-ext K λ n → pp (a n ℤ.· a (m ℤ.- pos 1)) (dbl (a n)) (f n)
      ∙ cong (_· f n) (pow-cong (e m n s (pos 1)))
      where
      e : ∀ m n s u → ((n ℤ.+ n) ℤ.+ s) ℤ.· (((m ℤ.- u) ℤ.+ (m ℤ.- u)) ℤ.+ s)
                      ℤ.+ (u ℤ.· ((n ℤ.+ n) ℤ.+ s) ℤ.+ u ℤ.· ((n ℤ.+ n) ℤ.+ s))
        ≡ ((n ℤ.+ n) ℤ.+ s) ℤ.· ((m ℤ.+ m) ℤ.+ s)
      e m n s u = solve! ℤCommRing

    US : (f : Vec) → Twisted f → ∀ m → U (S f) m ≡ S (V f) m
    US f ft m =
      sum-scale K (pow (dbl (a m))) (λ n → pow (a n ℤ.· a m) · f n)
      ∙ sum-ext K (λ n → pp (dbl (a m)) (a n ℤ.· a m) (f n)
          ∙ cong₂ _·_ (pow-cong (e₁ m n s (pos 1))) (cong f (sym (e₂ n (pos 1)))))
      ∙ sum-shift K F Fp (pos 1)
      where
      F : Vec
      F n = pow (a n ℤ.· a m) · f (n ℤ.- pos 1)

      e₁ : ∀ m n s u → (u ℤ.· ((m ℤ.+ m) ℤ.+ s) ℤ.+ u ℤ.· ((m ℤ.+ m) ℤ.+ s))
                       ℤ.+ ((n ℤ.+ n) ℤ.+ s) ℤ.· ((m ℤ.+ m) ℤ.+ s)
        ≡ (((n ℤ.+ u) ℤ.+ (n ℤ.+ u)) ℤ.+ s) ℤ.· ((m ℤ.+ m) ℤ.+ s)
      e₁ m n s u = solve! ℤCommRing

      e₂ : ∀ n u → (n ℤ.+ u) ℤ.- u ≡ n
      e₂ n u = solve! ℤCommRing

      e₃ : ∀ m n s k → (((n ℤ.+ k) ℤ.+ (n ℤ.+ k)) ℤ.+ s) ℤ.· ((m ℤ.+ m) ℤ.+ s) ℤ.+ (k ℤ.+ k) ℤ.· s
        ≡ ((n ℤ.+ n) ℤ.+ s) ℤ.· ((m ℤ.+ m) ℤ.+ s) ℤ.+ ((k ℤ.+ k) ℤ.+ (k ℤ.+ k)) ℤ.· (m ℤ.+ s)
      e₃ m n s k = solve! ℤCommRing

      e₄ : ∀ n k u → (n ℤ.+ k) ℤ.- u ≡ (n ℤ.- u) ℤ.+ k
      e₄ n k u = solve! ℤCommRing

      Fp : Periodic K F
      Fp n = cong (pow (a (n ℤ.+ Kz) ℤ.· a m) ·_) (cong f (e₄ n Kz (pos 1)) ∙ ft (n ℤ.- pos 1))
        ∙ pp (a (n ℤ.+ Kz) ℤ.· a m) (dbl Kz ℤ.· s) (f (n ℤ.- pos 1))
        ∙ cong (_· f (n ℤ.- pos 1)) (per _ _ (m ℤ.+ s) (e₃ m n s Kz))

    QU : (f : Vec) → ∀ n → Q (U f) n ≡ U (Q f) n
    QU f n = ·Assoc _ _ _ ∙ cong (_· f n) (·Comm _ _) ∙ sym (·Assoc _ _ _)

    QV : (f : Vec) → ∀ n → Q (V f) n ≡ pow (ℤ.- pos 4) · U (U (V (Q f))) n
    QV f n = sym (cong (pow (ℤ.- pos 4) ·_)
                   (pp3 (dbl (a n)) (dbl (a n)) (a (n ℤ.- pos 1) ℤ.· a (n ℤ.- pos 1)) (f (n ℤ.- pos 1)))
                 ∙ pp (ℤ.- pos 4) (dbl (a n) ℤ.+ (dbl (a n) ℤ.+ a (n ℤ.- pos 1) ℤ.· a (n ℤ.- pos 1))) (f (n ℤ.- pos 1))
                 ∙ cong (_· f (n ℤ.- pos 1)) (pow-cong (e n s (pos 1))))
      where
      e : ∀ n s u → ℤ.- (((u ℤ.+ u) ℤ.+ (u ℤ.+ u)) ℤ.· u)
          ℤ.+ ((u ℤ.· ((n ℤ.+ n) ℤ.+ s) ℤ.+ u ℤ.· ((n ℤ.+ n) ℤ.+ s))
               ℤ.+ ((u ℤ.· ((n ℤ.+ n) ℤ.+ s) ℤ.+ u ℤ.· ((n ℤ.+ n) ℤ.+ s))
                    ℤ.+ (((n ℤ.- u) ℤ.+ (n ℤ.- u)) ℤ.+ s) ℤ.· (((n ℤ.- u) ℤ.+ (n ℤ.- u)) ℤ.+ s)))
        ≡ ((n ℤ.+ n) ℤ.+ s) ℤ.· ((n ℤ.+ n) ℤ.+ s)
      e n s u = solve! ℤCommRing

    UV : (f : Vec) → ∀ n → U (V f) n ≡ pow (pos 4) · V (U f) n
    UV f n = cong (_· f (n ℤ.- pos 1)) (pow-cong (sym (e n s (pos 1))))
      ∙ sym (pp (pos 4) (dbl (a (n ℤ.- pos 1))) (f (n ℤ.- pos 1)))
      where
      e : ∀ n s u → ((u ℤ.+ u) ℤ.+ (u ℤ.+ u))
                    ℤ.+ ((((n ℤ.- u) ℤ.+ (n ℤ.- u)) ℤ.+ s) ℤ.+ (((n ℤ.- u) ℤ.+ (n ℤ.- u)) ℤ.+ s))
        ≡ ((n ℤ.+ n) ℤ.+ s) ℤ.+ ((n ℤ.+ n) ℤ.+ s)
      e n s u = solve! ℤCommRing

    U^K : (f : Vec) → ∀ n → iter K U f n ≡ σ · f n
    U^K f n = iterU K ∙ cong (_· f n) (per _ _ n (e n s Kz))
      where
      e : ∀ n s k → (((n ℤ.+ n) ℤ.+ s) ℤ.+ ((n ℤ.+ n) ℤ.+ s)) ℤ.· k
        ≡ (k ℤ.+ k) ℤ.· s ℤ.+ ((k ℤ.+ k) ℤ.+ (k ℤ.+ k)) ℤ.· n
      e n s k = solve! ℤCommRing

      step : ∀ x k u → u ℤ.· x ℤ.+ x ℤ.· k ≡ x ℤ.· (u ℤ.+ k)
      step x k u = solve! ℤCommRing

      iterU : (k : ℕ) → iter k U f n ≡ pow (dbl (a n) ℤ.· pos k) · f n
      iterU zero = sym (cong (_· f n) (pow-cong (ℤ.·AnnihilR (dbl (a n)))) ∙ ·IdL (f n))
      iterU (suc k) = cong (pow (dbl (a n)) ·_) (iterU k) ∙ pp (dbl (a n)) (dbl (a n) ℤ.· pos k) (f n)
        ∙ cong (_· f n) (pow-cong (step (dbl (a n)) (pos k) (pos 1)
                                   ∙ cong (dbl (a n) ℤ.·_) (sym (pos+ 1 k))))

    V^K : (f : Vec) → Twisted f → ∀ n → iter K V f n ≡ σ · f n
    V^K f ft n = iter-shift f K n
      ∙ sym (cong (σ ·_) (cong f (sym (e n Kz)) ∙ ft (n ℤ.- Kz))
             ∙ ·Assoc _ _ _ ∙ cong (_· f (n ℤ.- Kz)) σσ ∙ ·IdL _)
      where
      e : ∀ n k → (n ℤ.- k) ℤ.+ k ≡ n
      e n k = solve! ℤCommRing

    Q̄Q : (f : Vec) → ∀ n → Q̄ (Q f) n ≡ f n
    Q̄Q f n = cancel (a n ℤ.· a n) (f n)

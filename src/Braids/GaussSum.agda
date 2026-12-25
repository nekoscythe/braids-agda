{-
The Gauss sum with its sign, for every even K.

For ζ = exp(πi/K) with K even,

    G = Σ_{n<K} ζ^(n²) = √K · exp(πi/4).

Sati and Schreiber (arXiv:2505.22144) use this value to take c = exp(πi/12) in
their normalization c³ √K = G.  Here it is proved for every even K, with the
sign, in an abstract commutative ring.

THE SETTING.  C is a commutative ring (think ℂ) with a predicate Pos ("is a
positive real number") such that

    Pos 1,    Pos x → Pos y → Pos (x · y),    Pos x → x is invertible.

K = 2h with h ≥ 1, and ζ is an invertible element with

    ζ^K = -1                                                    (ζᴷ)
    ζ^b - ζ^(-b) = i · s b  with  Pos (s b),  for 0 < b < K      (sine)

where i = ζ^h, so i² = -1.  In ℂ, with ζ = exp(πi/K), i is the imaginary unit and
s b = 2 sin(πb/K) > 0, so both hold.  The function s gives the positive numbers
of (sine) by name; gauss-sum' takes them as "there is an s" instead.

THE THEOREMS:

    G·Ḡ          G · Ḡ = K,  where  Ḡ = Σ_{n<K} ζ^(-n²)
    G-value      G = (1 + i) · P   with  P = ∏_{0<b<h} s b
    Ḡ-value      Ḡ = (1 - i) · P
    gauss-sum    G = (1 + i) · P  for some P with Pos P and 2 P² = K
    G²           G² = i · K
    normalization   for r and c with r² = 2 and c³ r = 1 + i, the number
                    √K = r P has (√K)² = K and c³ √K = G
    TS³-normalized  hence (TS)³ = c³ √K · K, so (T̂Ŝ)³ = 1 in Braids.TorusAllK
                    with T̂ = T/c and Ŝ = S/√K

In ℂ, P > 0 and 2P² = K give P = √(K/2), so G = √(K/2) (1 + i) = √K exp(πi/4).
With r = √2 and c = exp(πi/12) the conditions of normalization hold, which is
the paper's choice.

THE PROOF.  Gauss's identity (Braids.GaussianBinomials)

    Σ_{k≤m} B m k s^k = ∏_{j=1}^{m} (1 + s^j)        (x = s²)

is used with s = ζ^(K-1) = -ζ⁻¹ and m = K-1.  Then x = ζ^(-2) has order K and
B (K-1) k s^k = ζ^(k²), so

    G = ∏_{j=1}^{K-1} (1 + η^j),     η = ζ^(K-1),  η^K = -1.

Pairing j with K-j gives  (1 + η^j)(1 + η^(K-j)) = η^j - η^(-j) = ζ^(Kj+K)(ζ^j - ζ^(-j)),
which is ± i · s j.  The middle factor is 1 + η^h, and the signs and powers of i
multiply to 1 + i.  For Ḡ the same theorem is used with ζ⁻¹ in place of ζ: it
satisfies the same hypotheses, with -i in place of i.  Finally G·Ḡ = K, by
orthogonality, gives 2P² = K.

A note on the proofs.  As in Braids.TorusAllK, each equation of exponents is
proved by the ring solver with every number written as a variable u, and then used
with u = 1.  Where a term must read  1 · x  for the solver, it is written  u · x,
which Agda computes to x when u = 1.
-}
module Braids.GaussSum where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Structure
open import Cubical.Data.Nat as ℕ using (ℕ ; zero ; suc)
open import Cubical.Data.Nat.Order
  using (_<_ ; _≤_ ; suc-≤-suc ; pred-≤-pred ; zero-≤ ; ≤SumLeft ; ≤-trans ; ≤-suc ; ≤-refl ; <Dec)
open import Cubical.Data.Empty as ⊥ using ()
open import Cubical.Relation.Nullary using (Dec ; yes ; no)
open import Cubical.Data.Int as ℤ using (ℤ ; pos ; negsuc ; pos+ ; pos0+)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_ ; inl ; inr)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Instances.Int using (ℤCommRing)
open import Cubical.Algebra.Ring.Properties using (module RingTheory)
open import Cubical.Tactics.CommRingSolver

open import Braids.RootsOfUnity
open import Braids.GaussianBinomials
open import Braids.TorusAllK using (module Torus)

-- ---------------------------------------------------------------------------
-- Every number is even or odd
-- ---------------------------------------------------------------------------

parity : (n : ℕ) → (Σ[ t ∈ ℕ ] n ≡ t ℕ.+ t) ⊎ (Σ[ t ∈ ℕ ] n ≡ suc (t ℕ.+ t))
parity zero = inl (0 , refl)
parity (suc n) with parity n
... | inl (t , p) = inr (t , cong suc p)
... | inr (t , p) = inl (suc t , cong suc (p ∙ sym (ℕ.+-suc t t)))

-- ---------------------------------------------------------------------------
-- The value of G
-- ---------------------------------------------------------------------------

module Value (C : CommRing ℓ-zero) (open CommRingStr (snd C))
  (Pos : ⟨ C ⟩ → Type) (Pos-1 : Pos 1r)
  (Pos-· : ∀ x y → Pos x → Pos y → Pos (x · y))
  (Pos-inv : ∀ x → Pos x → Σ[ y ∈ ⟨ C ⟩ ] x · y ≡ 1r)
  (h' : ℕ) (ζ ζ' : ⟨ C ⟩) (ζζ' : ζ · ζ' ≡ 1r) where
  open RingTheory (CommRing→Ring C) using (0LeftAnnihilates ; 0RightAnnihilates)
  open RootsOfUnity C
  open Power ζ ζ' ζζ'
  open Products C

  h K : ℕ
  h = suc h'
  K = h ℕ.+ h

  Kz Hz M : ℤ
  Kz = pos K
  Hz = pos h
  M = Kz ℤ.+ Kz

  K-even : Kz ≡ Hz ℤ.+ Hz
  K-even = pos+ h h

  i : ⟨ C ⟩
  i = pow Hz

  G Ḡ : ⟨ C ⟩
  G = sum K (λ n → pow (n ℤ.· n))
  Ḡ = sum K (λ n → pow (ℤ.- (n ℤ.· n)))

  P : (s : ℕ → ⟨ C ⟩) → ⟨ C ⟩
  P s = ∏ h' (λ j → s (suc j))

  private
    ∏-ext< : (n : ℕ) {f g : ℕ → ⟨ C ⟩} → (∀ j → j < n → f j ≡ g j) → ∏ n f ≡ ∏ n g
    ∏-ext< zero e = refl
    ∏-ext< (suc n) e = cong₂ _·_ (∏-ext< n (λ j p → e j (≤-suc p))) (e n ≤-refl)

    ∏-pos : (n : ℕ) (f : ℕ → ⟨ C ⟩) → (∀ j → j < n → Pos (f j)) → Pos (∏ n f)
    ∏-pos zero f p = Pos-1
    ∏-pos (suc n) f p = Pos-· _ _ (∏-pos n f (λ j q → p j (≤-suc q))) (p n ≤-refl)

    0<suc : (j : ℕ) → 0 < suc j
    0<suc j = suc-≤-suc zero-≤

    -- Pairing the factors of a product of odd length.
    pair : (n : ℕ) (g : ℤ → ⟨ C ⟩)
      → ∏ (suc (n ℕ.+ n)) (λ j → g (pos j))
        ≡ g (pos n) · ∏ n (λ j → g (pos j) · g (pos (n ℕ.+ n) ℤ.- pos j))
    pair zero g = ·IdL _ ∙ sym (·IdR _)
    pair (suc n) g =
      cong (λ N → ∏ (suc (suc N)) f) (ℕ.+-suc n n)
      ∙ cong (_· f (suc (suc (n ℕ.+ n)))) (∏-front (suc (n ℕ.+ n)) f ∙ cong (f 0 ·_) (pair n g'))
      ∙ r (f 0) (g (pos (suc n))) (∏ n (λ j → g' (pos j) · g' (pos (n ℕ.+ n) ℤ.- pos j)))
          (f (suc (suc (n ℕ.+ n))))
      ∙ cong (g (pos (suc n)) ·_)
          (cong₂ _·_ (cong (f 0 ·_) last) (∏-ext n inner)
           ∙ sym (∏-front n (λ j → g (pos j) · g (pos (suc n ℕ.+ suc n) ℤ.- pos j))))
      where
      f : ℕ → ⟨ C ⟩
      f j = g (pos j)
      g' : ℤ → ⟨ C ⟩
      g' z = g (z ℤ.+ pos 1)
      r : ∀ a b p d → (a · (b · p)) · d ≡ b · ((a · d) · p)
      r a b p d = solve! C
      last : f (suc (suc (n ℕ.+ n))) ≡ g (pos (suc n ℕ.+ suc n) ℤ.- pos 0)
      last = cong (λ N → g (pos (suc N))) (sym (ℕ.+-suc n n))
      e : ∀ N j u → ((N ℤ.+ u) ℤ.+ u) ℤ.- (j ℤ.+ u) ≡ (N ℤ.- j) ℤ.+ u
      e N j u = solve! ℤCommRing
      inner : ∀ j → g' (pos j) · g' (pos (n ℕ.+ n) ℤ.- pos j)
                  ≡ g (pos (suc j)) · g (pos (suc n ℕ.+ suc n) ℤ.- pos (suc j))
      inner j = cong (λ z → g (pos (suc j)) · g z)
        (sym (cong (λ N → pos (suc N) ℤ.- pos (suc j)) (ℕ.+-suc n n)
              ∙ e (pos (n ℕ.+ n)) (pos j) (pos 1)))

  module _ (ζᴷ : pow Kz ≡ - 1r) (s : ℕ → ⟨ C ⟩)
    (s-pos : ∀ b → 0 < b → b < K → Pos (s b))
    (sine : ∀ b → 0 < b → b < K → pow (pos b) - pow (ℤ.- pos b) ≡ i · s b) where

    -- -----------------------------------------------------------------------
    -- Facts about ζ
    -- -----------------------------------------------------------------------

    ζᴹ : pow M ≡ 1r
    ζᴹ = pow-+ Kz Kz ∙ cong₂ _·_ ζᴷ ζᴷ ∙ r
      where
      r : (- 1r) · (- 1r) ≡ 1r
      r = solve! C

    per : (x y t : ℤ) → x ≡ y ℤ.+ M ℤ.· t → pow x ≡ pow y
    per x y t e = pow-cong e ∙ period M ζᴹ y t

    minus : (x : ⟨ C ⟩) → pow Kz · x ≡ - x
    minus x = cong (_· x) ζᴷ ∙ r x
      where
      r : ∀ x → (- 1r) · x ≡ - x
      r x = solve! C

    i² : i · i ≡ - 1r
    i² = sym (pow-+ Hz Hz) ∙ pow-cong (sym K-even) ∙ ζᴷ

    pow-inv : (e : ℤ) → Invertible (pow e)
    pow-inv e = pow (ℤ.- e) , pow-neg e

    -- ζ^b - ζ^(-b) is invertible for 0 < b < K.
    sine-inv : ∀ b → 0 < b → b < K → Invertible (pow (pos b) - pow (ℤ.- pos b))
    sine-inv b p q = subst Invertible (sym (sine b p q)) (inv-· (pow-inv Hz) (Pos-inv _ (s-pos b p q)))

    P-pos : Pos (P s)
    P-pos = ∏-pos h' (λ j → s (suc j))
      (λ j j<h' → s-pos (suc j) (0<suc j) (≤-trans (suc-≤-suc j<h') ≤SumLeft))

    -- -----------------------------------------------------------------------
    -- Orthogonality, and G · Ḡ = K
    -- -----------------------------------------------------------------------

    private
      geometric : (e : ℤ) (N : ℕ) → (pow e - 1r) · sum N (λ n → pow (e ℤ.· n)) ≡ pow (e ℤ.· pos N) - 1r
      geometric e zero = 0RightAnnihilates _
        ∙ sym (cong (_- 1r) (pow-cong (ℤ.·AnnihilR e)) ∙ +InvR 1r)
      geometric e (suc N) = ·DistR+ _ _ _
        ∙ cong (_+ (pow e - 1r) · pow (e ℤ.· pos N)) (geometric e N)
        ∙ r (pow e) (pow (e ℤ.· pos N))
        ∙ cong (_- 1r) (sym (pow-+ e (e ℤ.· pos N)) ∙ pow-cong (q e (pos N) (pos 1)))
        where
        r : ∀ y w → (w - 1r) + (y - 1r) · w ≡ y · w - 1r
        r y w = solve! C
        q : ∀ e n u → u ℤ.· e ℤ.+ e ℤ.· n ≡ e ℤ.· (n ℤ.+ u)
        q e n u = solve! ℤCommRing

    -- THEOREM.  Σ_{n<K} ζ^(2jn) = 0  for 0 < j < K.
    orth : ∀ j → 0 < j → j < K → sum K (λ n → pow ((pos j ℤ.+ pos j) ℤ.· n)) ≡ 0r
    orth j p q = cancel-inv unit
      (·Comm _ _ ∙ geometric (pos j ℤ.+ pos j) K
       ∙ cong (_- 1r) (per _ (pos 0) (pos j) (e (pos j) Kz ∙ pos0+ _)) ∙ +InvR 1r
       ∙ sym (0LeftAnnihilates _))
      where
      e : ∀ j k → (j ℤ.+ j) ℤ.· k ≡ (k ℤ.+ k) ℤ.· j
      e j k = solve! ℤCommRing
      r : ∀ x y → x · x - x · y ≡ x · (x - y)
      r x y = solve! C
      unit : Invertible (pow (pos j ℤ.+ pos j) - 1r)
      unit = subst Invertible
        (sym (cong₂ _-_ (pow-+ (pos j) (pos j)) (sym (pow-neg (pos j))) ∙ r _ _))
        (inv-· (pow-inv (pos j)) (sine-inv j p q))

    -- The same, in the form Braids.TorusAllK uses.
    orth' : ∀ j → 0 < j → j < K → sum K (λ n → pow ((n ℤ.+ n) ℤ.· pos j)) ≡ 0r
    orth' j p q = sum-ext K (λ n → pow-cong (e n (pos j))) ∙ orth j p q
      where
      e : ∀ n j → (n ℤ.+ n) ℤ.· j ≡ (j ℤ.+ j) ℤ.· n
      e n j = solve! ℤCommRing

    -- THEOREM.  G · Ḡ = K.
    G·Ḡ : G · Ḡ ≡ nat K
    G·Ḡ =
      sum-scale K G _
      ∙ sum-ext K inner
      ∙ sum-swap K K F
      ∙ sum-ext K (λ m → sym (sum-scale K (pow (m ℤ.· m)) (λ n → pow ((m ℤ.+ m) ℤ.· n))))
      ∙ sum-select K O (sum-1 K) orth (λ m → pow (m ℤ.· m))
      ∙ ·IdR _
      where
      F : ℤ → ℤ → ⟨ C ⟩
      F n m = pow (m ℤ.· m) · pow ((m ℤ.+ m) ℤ.· n)

      O : Vec
      O m = sum K (λ n → pow ((m ℤ.+ m) ℤ.· n))

      e : ∀ n m → ℤ.- (n ℤ.· n) ℤ.+ (m ℤ.+ n) ℤ.· (m ℤ.+ n) ≡ m ℤ.· m ℤ.+ (m ℤ.+ m) ℤ.· n
      e n m = solve! ℤCommRing

      inner : ∀ n → G · pow (ℤ.- (n ℤ.· n)) ≡ sum K (F n)
      inner n =
        cong (_· pow (ℤ.- (n ℤ.· n)))
          (sym (sum-shift K (λ m → pow (m ℤ.· m)) (Torus.square-per C h ζ ζ' ζζ' ζᴹ orth') n))
        ∙ ·Comm _ _
        ∙ sum-scale K (pow (ℤ.- (n ℤ.· n))) _
        ∙ sum-ext K (λ m → sym (pow-+ (ℤ.- (n ℤ.· n)) ((m ℤ.+ n) ℤ.· (m ℤ.+ n))) ∙ pow-cong (e n m)
                          ∙ pow-+ (m ℤ.· m) ((m ℤ.+ m) ℤ.· n))

    -- -----------------------------------------------------------------------
    -- G as a product
    -- -----------------------------------------------------------------------

    c a : ℤ
    c = Kz ℤ.- pos 1
    a = c ℤ.+ c

    open GaussianBinomials C ζ ζ' ζζ' a

    -- K = m₀ + 1
    m₀ : ℕ
    m₀ = h' ℕ.+ suc h'

    private
      xᴷ : X (pos (suc m₀)) ≡ 1r
      xᴷ = per _ (pos 0) c (e c Kz ∙ pos0+ _)
        where
        e : ∀ c k → (c ℤ.+ c) ℤ.· k ≡ (k ℤ.+ k) ℤ.· c
        e c k = solve! ℤCommRing

      -- 1 - x^b = 1 - ζ^(-2b) = ζ^(-b) (ζ^b - ζ^(-b))
      x-inv : ∀ j → j < m₀ → Invertible (1r - X (pos (suc j)))
      x-inv j p = subst Invertible
        (sym (cong (λ y → 1r - y) (xb (pos (suc j))) ∙ one-minus (pos (suc j))))
        (inv-· (pow-inv (ℤ.- pos (suc j))) (sine-inv (suc j) (0<suc j) (suc-≤-suc p)))
        where
        e : ∀ k b u → ((k ℤ.- u) ℤ.+ (k ℤ.- u)) ℤ.· b ≡ ℤ.- (u ℤ.· (b ℤ.+ b)) ℤ.+ (k ℤ.+ k) ℤ.· b
        e k b u = solve! ℤCommRing
        xb : ∀ b → X b ≡ pow (ℤ.- (b ℤ.+ b))
        xb b = per _ _ b (e Kz b (pos 1))
        f : ∀ b → ℤ.- (b ℤ.+ b) ≡ ℤ.- b ℤ.+ ℤ.- b
        f b = solve! ℤCommRing
        r : ∀ y x → y · x - y · y ≡ y · (x - y)
        r y x = solve! C
        one-minus : ∀ b → 1r - pow (ℤ.- (b ℤ.+ b)) ≡ pow (ℤ.- b) · (pow b - pow (ℤ.- b))
        one-minus b = cong₂ _-_ (sym (·Comm _ _ ∙ pow-neg b)) (pow-cong (f b) ∙ pow-+ (ℤ.- b) (ℤ.- b)) ∙ r (pow (ℤ.- b)) (pow b)

      -- ∏_{j<k} (- x^(-(j+1))) = ζ^(k² - c k)
      coeff : ∀ k → ∏ k (λ j → - X (ℤ.- pos (suc j))) ≡ pow (pos k ℤ.· pos k ℤ.- c ℤ.· pos k)
      coeff zero = sym (pow-cong (cong (λ z → pos 0 ℤ.- z) (ℤ.·AnnihilR c)))
      coeff (suc k) =
        cong₂ _·_ (coeff k) (sym (minus (X (ℤ.- pos (suc k)))))
        ∙ cong (pow (pos k ℤ.· pos k ℤ.- c ℤ.· pos k) ·_) (sym (pow-+ Kz (a ℤ.· ℤ.- pos (suc k))))
        ∙ sym (pow-+ (pos k ℤ.· pos k ℤ.- c ℤ.· pos k) (Kz ℤ.+ a ℤ.· ℤ.- pos (suc k)))
        ∙ per _ _ (ℤ.- pos k) (e Kz (pos k) (pos 1))
        where
        e : ∀ K k u → (k ℤ.· k ℤ.- (K ℤ.- u) ℤ.· k) ℤ.+ (u ℤ.· K ℤ.+ ((K ℤ.- u) ℤ.+ (K ℤ.- u)) ℤ.· ℤ.- (k ℤ.+ u))
          ≡ ((k ℤ.+ u) ℤ.· (k ℤ.+ u) ℤ.- (K ℤ.- u) ℤ.· (k ℤ.+ u)) ℤ.+ (K ℤ.+ K) ℤ.· ℤ.- k
        e K k u = solve! ℤCommRing

      term : ∀ k → k < K → pow (pos k ℤ.· pos k) ≡ B m₀ k · pow (c ℤ.· pos k)
      term k p = sym (cong (_· pow (c ℤ.· pos k)) (B-at-root m₀ xᴷ x-inv k (pred-≤-pred p) ∙ coeff k)
        ∙ sym (pow-+ (pos k ℤ.· pos k ℤ.- c ℤ.· pos k) (c ℤ.· pos k)) ∙ pow-cong (e (pos k ℤ.· pos k) (c ℤ.· pos k)))
        where
        e : ∀ x y → (x ℤ.- y) ℤ.+ y ≡ x
        e x y = solve! ℤCommRing

    -- THEOREM.  G = ∏_{j=1}^{K-1} (1 + η^j)  with  η = ζ^(K-1).
    G-product : G ≡ ∏ m₀ (λ j → 1r + pow (c ℤ.· pos (suc j)))
    G-product = sum≡∑ K _ ∙ ∑-ext< K term ∙ gauss-H c refl m₀

    -- -----------------------------------------------------------------------
    -- Pairing the factors
    -- -----------------------------------------------------------------------

    private
      g : ℤ → ⟨ C ⟩
      g z = 1r + pow (c ℤ.· (z ℤ.+ pos 1))

      φ : ℕ → ⟨ C ⟩
      φ j = pow (Kz ℤ.· pos j ℤ.+ Hz)

      -- (1 + η^b)(1 + η^(K-b)) = ζ^(K(b-1) + h) s b   for b = j + 1
      pair-factor : ∀ j → j < h' → g (pos j) · g (pos (h' ℕ.+ h') ℤ.- pos j) ≡ φ j · s (suc j)
      pair-factor j j<h' =
        cong (λ z → g (pos j) · g (z ℤ.- pos j)) (pos+ h' h')
        ∙ r₁ (pow (c ℤ.· pos (suc j))) (pow (c ℤ.· (((pos h' ℤ.+ pos h') ℤ.- pos j) ℤ.+ pos 1)))
        ∙ cong₂ _+_
            (cong₂ _+_ p-eq q-eq ∙ r₂ (pow (Kz ℤ.· pos j)) (pow (pos (suc j))) (pow (ℤ.- pos (suc j)))
               (sym (pow-+ (Kz ℤ.· Jz) (pos (suc j)))) (sym (pow-+ (Kz ℤ.· Jz) (ℤ.- pos (suc j)))))
            (cong (1r +_) pq-eq ∙ +InvR 1r)
        ∙ +IdR _
        ∙ cong (pow (Kz ℤ.· pos j) ·_) (sine (suc j) (0<suc j) j+1<K)
        ∙ ·Assoc _ _ _ ∙ cong (_· s (suc j)) (sym (pow-+ (Kz ℤ.· Jz) Hz))
        where
        Jz H' : ℤ
        Jz = pos j
        H' = pos h'

        j+1<K : suc j < K
        j+1<K = ≤-trans (suc-≤-suc j<h') ≤SumLeft

        r₁ : ∀ p q → (1r + p) · (1r + q) ≡ (p + q) + (1r + p · q)
        r₁ p q = solve! C

        r₂ : ∀ w x y {wx wy} → w · x ≡ wx → w · y ≡ wy → - wy + wx ≡ w · (x - y)
        r₂ w x y p q = cong₂ (λ a b → - b + a) (sym p) (sym q) ∙ solve-it w x y
          where
          solve-it : ∀ w x y → - (w · y) + w · x ≡ w · (x - y)
          solve-it w x y = solve! C

        e₁ : ∀ k Jz u → (k ℤ.- u) ℤ.· (Jz ℤ.+ u) ≡ u ℤ.· k ℤ.+ (k ℤ.· Jz ℤ.+ ℤ.- (u ℤ.· (Jz ℤ.+ u)))
        e₁ k Jz u = solve! ℤCommRing

        e₂ : ∀ H Jz u
          → (((H ℤ.+ u) ℤ.+ (H ℤ.+ u)) ℤ.- u) ℤ.· (((H ℤ.+ H) ℤ.- Jz) ℤ.+ u)
            ≡ (((H ℤ.+ u) ℤ.+ (H ℤ.+ u)) ℤ.· Jz ℤ.+ u ℤ.· (Jz ℤ.+ u))
              ℤ.+ ((((H ℤ.+ u) ℤ.+ (H ℤ.+ u)) ℤ.+ ((H ℤ.+ u) ℤ.+ (H ℤ.+ u))) ℤ.· (H ℤ.- Jz))
        e₂ H Jz u = solve! ℤCommRing

        e₃ : ∀ H Jz u
          → (((H ℤ.+ u) ℤ.+ (H ℤ.+ u)) ℤ.- u) ℤ.· (Jz ℤ.+ u)
            ℤ.+ (((H ℤ.+ u) ℤ.+ (H ℤ.+ u)) ℤ.- u) ℤ.· (((H ℤ.+ H) ℤ.- Jz) ℤ.+ u)
            ≡ u ℤ.· ((H ℤ.+ u) ℤ.+ (H ℤ.+ u))
              ℤ.+ ((((H ℤ.+ u) ℤ.+ (H ℤ.+ u)) ℤ.+ ((H ℤ.+ u) ℤ.+ (H ℤ.+ u))) ℤ.· H)
        e₃ H Jz u = solve! ℤCommRing

        p-eq : pow (c ℤ.· pos (suc j)) ≡ - pow (Kz ℤ.· Jz ℤ.+ ℤ.- pos (suc j))
        p-eq = pow-cong (e₁ Kz Jz (pos 1)) ∙ pow-+ Kz (Kz ℤ.· Jz ℤ.+ ℤ.- pos (suc j)) ∙ minus (pow (Kz ℤ.· Jz ℤ.+ ℤ.- pos (suc j)))

        q-eq : pow (c ℤ.· (((H' ℤ.+ H') ℤ.- Jz) ℤ.+ pos 1)) ≡ pow (Kz ℤ.· Jz ℤ.+ pos (suc j))
        q-eq = per _ _ (H' ℤ.- Jz)
          (cong (λ k → (k ℤ.- pos 1) ℤ.· (((H' ℤ.+ H') ℤ.- Jz) ℤ.+ pos 1)) K-even
           ∙ e₂ H' Jz (pos 1)
           ∙ cong (λ k → (k ℤ.· Jz ℤ.+ pos (suc j)) ℤ.+ (k ℤ.+ k) ℤ.· (H' ℤ.- Jz)) (sym K-even))

        pq-eq : pow (c ℤ.· pos (suc j)) · pow (c ℤ.· (((H' ℤ.+ H') ℤ.- Jz) ℤ.+ pos 1)) ≡ - 1r
        pq-eq = sym (pow-+ (c ℤ.· pos (suc j)) (c ℤ.· (((H' ℤ.+ H') ℤ.- Jz) ℤ.+ pos 1)))
          ∙ per _ Kz H'
              (cong (λ k → (k ℤ.- pos 1) ℤ.· (Jz ℤ.+ pos 1)
                           ℤ.+ (k ℤ.- pos 1) ℤ.· (((H' ℤ.+ H') ℤ.- Jz) ℤ.+ pos 1)) K-even
               ∙ e₃ H' Jz (pos 1)
               ∙ cong (λ k → k ℤ.+ (k ℤ.+ k) ℤ.· H') (sym K-even))
          ∙ ζᴷ

      Φ-even : ∀ t → ∏ (t ℕ.+ t) φ ≡ 1r
      Φ-even zero = refl
      Φ-even (suc t) =
        cong (λ N → ∏ (suc N) φ) (ℕ.+-suc t t)
        ∙ cong (λ y → (y · φ (t ℕ.+ t)) · φ (suc (t ℕ.+ t))) (Φ-even t)
        ∙ cong (_· φ (suc (t ℕ.+ t))) (·IdL (φ (t ℕ.+ t)))
        ∙ sym (pow-+ (Kz ℤ.· pos (t ℕ.+ t) ℤ.+ Hz) (Kz ℤ.· pos (suc (t ℕ.+ t)) ℤ.+ Hz))
        ∙ per _ (pos 0) ((pos t ℤ.+ pos t) ℤ.+ pos 1)
            (cong (λ (k , n) → (k ℤ.· n ℤ.+ Hz) ℤ.+ (k ℤ.· (n ℤ.+ pos 1) ℤ.+ Hz))
                  (ΣPathP (K-even , pos+ t t))
             ∙ e Hz (pos t) (pos 1)
             ∙ cong (λ k → pos 0 ℤ.+ (k ℤ.+ k) ℤ.· ((pos t ℤ.+ pos t) ℤ.+ pos 1)) (sym K-even))
        where
        e : ∀ H T u → ((H ℤ.+ H) ℤ.· (T ℤ.+ T) ℤ.+ u ℤ.· H) ℤ.+ ((H ℤ.+ H) ℤ.· ((T ℤ.+ T) ℤ.+ u) ℤ.+ u ℤ.· H)
          ≡ pos 0 ℤ.+ ((H ℤ.+ H) ℤ.+ (H ℤ.+ H)) ℤ.· ((T ℤ.+ T) ℤ.+ u)
        e H T u = solve! ℤCommRing

      Φ-odd : ∀ t → ∏ (suc (t ℕ.+ t)) φ ≡ i
      Φ-odd t = cong (_· φ (t ℕ.+ t)) (Φ-even t) ∙ ·IdL _
        ∙ per _ _ (pos t) (cong (λ n → Kz ℤ.· n ℤ.+ Hz) (pos+ t t) ∙ e Kz (pos t) Hz)
        where
        e : ∀ k T h → k ℤ.· (T ℤ.+ T) ℤ.+ h ≡ h ℤ.+ (k ℤ.+ k) ℤ.· T
        e k T h = solve! ℤCommRing

      -- G = (1 + η^h) · ∏_{j<h-1} φ j · P
      G-paired : G ≡ (1r + pow (c ℤ.· Hz)) · (∏ h' φ · P s)
      G-paired = G-product
        ∙ cong (λ N → ∏ N (λ j → g (pos j))) (ℕ.+-suc h' h')
        ∙ pair h' g
        ∙ cong (g (pos h') ·_) (∏-ext< h' pair-factor ∙ ∏-· h' φ (λ j → s (suc j)))

    -- THEOREM.  G = (1 + i) · P.
    G-value : G ≡ (1r + i) · P s
    G-value = cases (parity h')
      where
      cases : (Σ[ t ∈ ℕ ] h' ≡ t ℕ.+ t) ⊎ (Σ[ t ∈ ℕ ] h' ≡ suc (t ℕ.+ t)) → G ≡ (1r + i) · P s
      -- h odd: the middle factor is 1 + i and the rest is 1.
      cases (inl (t , p)) = G-paired
        ∙ cong₂ (λ y z → (1r + y) · (z · P s)) mid (cong (λ n → ∏ n φ) p ∙ Φ-even t)
        ∙ cong ((1r + i) ·_) (·IdL _)
        where
        T = pos t
        Hz≡ : Hz ≡ (T ℤ.+ T) ℤ.+ pos 1
        Hz≡ = cong (λ n → pos (suc n)) p ∙ cong (ℤ._+ pos 1) (pos+ t t)
        e : ∀ T u → (((((T ℤ.+ T) ℤ.+ u) ℤ.+ ((T ℤ.+ T) ℤ.+ u)) ℤ.- u) ℤ.· ((T ℤ.+ T) ℤ.+ u))
          ≡ u ℤ.· ((T ℤ.+ T) ℤ.+ u)
            ℤ.+ ((((T ℤ.+ T) ℤ.+ u) ℤ.+ ((T ℤ.+ T) ℤ.+ u)) ℤ.+ (((T ℤ.+ T) ℤ.+ u) ℤ.+ ((T ℤ.+ T) ℤ.+ u))) ℤ.· T
        e T u = solve! ℤCommRing
        mid : pow (c ℤ.· Hz) ≡ i
        mid = per _ _ T
          (cong (λ k → (k ℤ.- pos 1) ℤ.· Hz) K-even
           ∙ cong (λ x → ((x ℤ.+ x) ℤ.- pos 1) ℤ.· x) Hz≡
           ∙ e T (pos 1)
           ∙ cong (λ x → x ℤ.+ ((x ℤ.+ x) ℤ.+ (x ℤ.+ x)) ℤ.· T) (sym Hz≡)
           ∙ cong (λ k → Hz ℤ.+ (k ℤ.+ k) ℤ.· T) (sym K-even))
      -- h even: the middle factor is 1 + i⁻¹ and the rest is i.
      cases (inr (t , p)) = G-paired
        ∙ cong (λ z → (1r + pow (c ℤ.· Hz)) · (z · P s)) (cong (λ n → ∏ n φ) p ∙ Φ-odd t)
        ∙ r (pow (c ℤ.· Hz)) i (P s)
        ∙ cong (λ y → (i + y) · P s) mid
        ∙ cong (_· P s) (+Comm i 1r)
        where
        T = pos t
        Hz≡ : Hz ≡ ((T ℤ.+ T) ℤ.+ pos 1) ℤ.+ pos 1
        Hz≡ = cong (λ n → pos (suc n)) p ∙ cong (λ x → (x ℤ.+ pos 1) ℤ.+ pos 1) (pos+ t t)
        r : ∀ y i p → (1r + y) · (i · p) ≡ (i + y · i) · p
        r y i p = solve! C
        e : ∀ T u → let x = ((T ℤ.+ T) ℤ.+ u) ℤ.+ u in
          ((x ℤ.+ x) ℤ.- u) ℤ.· x ℤ.+ u ℤ.· x ≡ pos 0 ℤ.+ ((x ℤ.+ x) ℤ.+ (x ℤ.+ x)) ℤ.· (T ℤ.+ u)
        e T u = solve! ℤCommRing
        mid : pow (c ℤ.· Hz) · i ≡ 1r
        mid = sym (pow-+ (c ℤ.· Hz) Hz)
          ∙ per _ (pos 0) (T ℤ.+ pos 1)
              (cong (λ k → (k ℤ.- pos 1) ℤ.· Hz ℤ.+ Hz) K-even
               ∙ cong (λ x → ((x ℤ.+ x) ℤ.- pos 1) ℤ.· x ℤ.+ x) Hz≡
               ∙ e T (pos 1)
               ∙ cong (λ x → pos 0 ℤ.+ ((x ℤ.+ x) ℤ.+ (x ℤ.+ x)) ℤ.· (T ℤ.+ pos 1)) (sym Hz≡)
               ∙ cong (λ k → pos 0 ℤ.+ (k ℤ.+ k) ℤ.· (T ℤ.+ pos 1)) (sym K-even))

-- ---------------------------------------------------------------------------
-- The theorem
-- ---------------------------------------------------------------------------

module GaussSum (C : CommRing ℓ-zero) (open CommRingStr (snd C))
  (Pos : ⟨ C ⟩ → Type) (Pos-1 : Pos 1r)
  (Pos-· : ∀ x y → Pos x → Pos y → Pos (x · y))
  (Pos-inv : ∀ x → Pos x → Σ[ y ∈ ⟨ C ⟩ ] x · y ≡ 1r)
  (h' : ℕ) (ζ ζ' : ⟨ C ⟩) (ζζ' : ζ · ζ' ≡ 1r) where
  open RingTheory (CommRing→Ring C) using (0LeftAnnihilates ; 0RightAnnihilates)
  open RootsOfUnity C
  open Power ζ ζ' ζζ'
  open Products C
  open Value C Pos Pos-1 Pos-· Pos-inv h' ζ ζ' ζζ' public

  private
    ζ'ζ : ζ' · ζ ≡ 1r
    ζ'ζ = ·Comm ζ' ζ ∙ ζζ'

    module P⁻ = Power ζ' ζ ζ'ζ
    module V⁻ = Value C Pos Pos-1 Pos-· Pos-inv h' ζ' ζ ζ'ζ

    -- The powers of ζ⁻¹ are the powers of ζ with the sign of the exponent changed.
    inv-pow : (n : ℤ) → P⁻.pow n · pow n ≡ 1r
    inv-pow (pos zero) = ·IdL 1r
    inv-pow (pos (suc n)) = r ζ' ζ _ _ ∙ cong₂ _·_ ζ'ζ (inv-pow (pos n)) ∙ ·IdL 1r
      where
      r : ∀ a b x y → (a · x) · (b · y) ≡ (a · b) · (x · y)
      r a b x y = solve! C
    inv-pow (negsuc zero) = ζζ'
    inv-pow (negsuc (suc n)) = r ζ ζ' _ _ ∙ cong₂ _·_ ζζ' (inv-pow (negsuc n)) ∙ ·IdL 1r
      where
      r : ∀ a b x y → (a · x) · (b · y) ≡ (a · b) · (x · y)
      r a b x y = solve! C

    pow⁻ : (n : ℤ) → P⁻.pow n ≡ pow (ℤ.- n)
    pow⁻ n = sym (·IdR _) ∙ cong (P⁻.pow n ·_) (sym (pow-neg n)) ∙ ·Assoc _ _ _
      ∙ cong (_· pow (ℤ.- n)) (inv-pow n) ∙ ·IdL _

  module _ (ζᴷ : pow Kz ≡ - 1r) (s : ℕ → ⟨ C ⟩)
    (s-pos : ∀ b → 0 < b → b < K → Pos (s b))
    (sine : ∀ b → 0 < b → b < K → pow (pos b) - pow (ℤ.- pos b) ≡ i · s b) where

    private
      -- ζ⁻¹ satisfies the hypotheses, with ζ^(-h) = -i in place of i.
      neg-of : {x y : ⟨ C ⟩} → x · y ≡ 1r → y ≡ - 1r → x ≡ - 1r
      neg-of {x} {y} xy y≡ =
        sym (·IdR x) ∙ cong (x ·_) (sym yy) ∙ ·Assoc x y y ∙ cong (_· y) xy ∙ ·IdL y ∙ y≡
        where
        r : (- 1r) · (- 1r) ≡ 1r
        r = solve! C
        yy : y · y ≡ 1r
        yy = cong₂ _·_ y≡ y≡ ∙ r

      ζᴷ⁻ : P⁻.pow Kz ≡ - 1r
      ζᴷ⁻ = pow⁻ Kz ∙ neg-of (·Comm _ _ ∙ pow-neg Kz) ζᴷ

      i⁻ : P⁻.pow Hz ≡ - i
      i⁻ = pow⁻ Hz
        ∙ sym (·IdR _) ∙ cong (pow (ℤ.- Hz) ·_) (sym (cong -_ (i² ζᴷ s s-pos sine) ∙ r₁))
        ∙ r₂ (pow (ℤ.- Hz)) i
        ∙ cong (λ z → - (z · i)) (·Comm _ _ ∙ pow-neg Hz) ∙ cong -_ (·IdL i)
        where
        r₁ : - (- 1r) ≡ 1r
        r₁ = solve! C
        r₂ : ∀ x y → x · (- (y · y)) ≡ - ((x · y) · y)
        r₂ x y = solve! C

      sine⁻ : ∀ b → 0 < b → b < K → P⁻.pow (pos b) - P⁻.pow (ℤ.- pos b) ≡ P⁻.pow Hz · s b
      sine⁻ b p q = cong₂ _-_ (pow⁻ (pos b)) (pow⁻ (ℤ.- pos b) ∙ pow-cong (ℤ.-Involutive (pos b)))
        ∙ r _ _ ∙ cong -_ (sine b p q) ∙ r' i (s b) ∙ cong (_· s b) (sym i⁻)
        where
        r : ∀ x y → y - x ≡ - (x - y)
        r x y = solve! C
        r' : ∀ x y → - (x · y) ≡ (- x) · y
        r' x y = solve! C

      Gv = G-value ζᴷ s s-pos sine

    -- THEOREM.  Ḡ = (1 - i) · P.
    Ḡ-value : Ḡ ≡ (1r - i) · P s
    Ḡ-value = sum-ext K (λ n → sym (pow⁻ (n ℤ.· n)))
      ∙ V⁻.G-value ζᴷ⁻ s s-pos sine⁻
      ∙ cong (λ y → (1r + y) · P s) i⁻

    -- THEOREM.  2 P² = K.
    two-P² : nat 2 · (P s · P s) ≡ nat K
    two-P² = sym (cong₂ _·_ Gv Ḡ-value ∙ r i (P s)
                  ∙ cong (λ z → nat 2 · (P s · P s) - z · (P s · P s))
                      (cong (1r +_) (i² ζᴷ s s-pos sine) ∙ +InvR 1r)
                  ∙ r' _ _)
      ∙ G·Ḡ ζᴷ s s-pos sine
      where
      r : ∀ i p → ((1r + i) · p) · ((1r - i) · p) ≡ ((0r + 1r) + 1r) · (p · p) - (1r + i · i) · (p · p)
      r i p = solve! C
      r' : ∀ x y → x - 0r · y ≡ x
      r' x y = solve! C

    -- THEOREM.  The Gauss sum with its sign:  G = (1 + i) P  with  P > 0  and  2 P² = K.
    gauss-sum : Σ[ p ∈ ⟨ C ⟩ ] Pos p × (G ≡ (1r + i) · p) × (nat 2 · (p · p) ≡ nat K)
    gauss-sum = P s , P-pos ζᴷ s s-pos sine , Gv , two-P²

    -- THEOREM.  G² = i K.
    G² : G · G ≡ i · nat K
    G² = cong₂ _·_ Gv Gv ∙ r i (P s)
      ∙ cong (λ z → i · (nat 2 · (P s · P s)) + z · (P s · P s))
          (cong (1r +_) (i² ζᴷ s s-pos sine) ∙ +InvR 1r)
      ∙ r' _ _
      ∙ cong (i ·_) two-P²
      where
      r : ∀ i p → ((1r + i) · p) · ((1r + i) · p) ≡ i · (((0r + 1r) + 1r) · (p · p)) + (1r + i · i) · (p · p)
      r i p = solve! C
      r' : ∀ x y → x + 0r · y ≡ x
      r' x y = solve! C

    -- -----------------------------------------------------------------------
    -- The normalization of Sati and Schreiber
    -- -----------------------------------------------------------------------

    -- THEOREM.  If r² = 2 and c³ r = 1 + i, then √K = r P has (√K)² = K and c³ √K = G.
    -- In ℂ:  r = √2,  c = exp(πi/12).
    normalization : (r c : ⟨ C ⟩) → r · r ≡ nat 2 → (c · c · c) · r ≡ 1r + i
      → ((r · P s) · (r · P s) ≡ nat K) × ((c · c · c) · (r · P s) ≡ G)
    normalization r c rr ccc =
      (q r (P s) ∙ cong (_· (P s · P s)) rr ∙ two-P²) ,
      (·Assoc _ _ _ ∙ cong (_· P s) ccc ∙ sym Gv)
      where
      q : ∀ r p → (r · p) · (r · p) ≡ (r · r) · (p · p)
      q r p = solve! C

    private
      module Tor = Torus C h ζ ζ' ζζ'

    -- THEOREM.  (TS)³ = c³ √K · K, which is (T̂Ŝ)³ = 1 for T̂ = T/c and Ŝ = S/√K.
    TS³-normalized : (r c : ⟨ C ⟩) → r · r ≡ nat 2 → (c · c · c) · r ≡ 1r + i
      → (f : Vec) → Periodic K f
      → ∀ m → Tor.T (Tor.S (Tor.T (Tor.S (Tor.T (Tor.S f))))) m ≡ (c · c · c) · ((r · P s) · (nat K · f m))
    TS³-normalized r c rr ccc f p m =
      Tor.TS³ (ζᴹ ζᴷ s s-pos sine) (orth' ζᴷ s s-pos sine) f p m
      ∙ cong (_· (nat K · f m)) (sym (snd (normalization r c rr ccc)))
      ∙ sym (·Assoc _ _ _)

  -- -------------------------------------------------------------------------
  -- The same, with "there is a positive s" in the hypothesis
  -- -------------------------------------------------------------------------

  module _ (ζᴷ : pow Kz ≡ - 1r)
    (sine : ∀ b → 0 < b → b < K → Σ[ t ∈ ⟨ C ⟩ ] Pos t × (pow (pos b) - pow (ℤ.- pos b) ≡ i · t)) where

    private
      pick : (b : ℕ) → Dec (0 < b) → Dec (b < K) → ⟨ C ⟩
      pick b (yes p) (yes q) = fst (sine b p q)
      pick b _ _ = 1r

      pick-pos : (b : ℕ) (d₁ : Dec (0 < b)) (d₂ : Dec (b < K)) → 0 < b → b < K → Pos (pick b d₁ d₂)
      pick-pos b (yes p) (yes q) _ _ = fst (snd (sine b p q))
      pick-pos b (no ¬p) _ p _ = ⊥.rec (¬p p)
      pick-pos b (yes _) (no ¬q) _ q = ⊥.rec (¬q q)

      pick-sine : (b : ℕ) (d₁ : Dec (0 < b)) (d₂ : Dec (b < K)) → 0 < b → b < K
        → pow (pos b) - pow (ℤ.- pos b) ≡ i · pick b d₁ d₂
      pick-sine b (yes p) (yes q) _ _ = snd (snd (sine b p q))
      pick-sine b (no ¬p) _ p _ = ⊥.rec (¬p p)
      pick-sine b (yes _) (no ¬q) _ q = ⊥.rec (¬q q)

      s : ℕ → ⟨ C ⟩
      s b = pick b (<Dec 0 b) (<Dec b K)

    -- THEOREM.  The Gauss sum with its sign, from the hypotheses as stated in words.
    gauss-sum' : Σ[ p ∈ ⟨ C ⟩ ] Pos p × (G ≡ (1r + i) · p) × (nat 2 · (p · p) ≡ nat K)
    gauss-sum' = gauss-sum ζᴷ s
      (λ b → pick-pos b (<Dec 0 b) (<Dec b K))
      (λ b → pick-sine b (<Dec 0 b) (<Dec b K))

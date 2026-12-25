{-
One Fibonacci qubit has infinitely many braid gates: the powers of the braid
σ₀σ₁⁻¹ are pairwise different gates, even up to a global phase.

THE BRAID.  M is the gate of σ₀σ₁⁻¹ on the qubit of Braids.FibonacciGates, or
on the genuine unitary qubit; the two differ by a change of basis, which keeps
determinants and traces.  Its determinant is 1 and its trace is

    t  =  1 - τ  =  τ²  ≈  0.382.

THE IDEA.  The numbers of the qubit live in ℤ[ζ], ζ = e^(2πi/5), and ζ ↦ ζ²
is a ring automorphism of ℤ[ζ].  It sends τ = ζ + ζ⁻¹ to ζ² + ζ⁻² = -φ, where
φ = (1 + √5)/2.  So it sends t to

    t'  =  1 + φ  =  φ²  ≈  2.618,

a real number bigger than 2.  For a matrix of determinant 1, Cayley–Hamilton
says  M² = t M - 1,  so the traces  tₙ = tr(Mⁿ)  satisfy

    t₀ = 2,   t₁ = t,   tₙ₊₂ = t tₙ₊₁ - tₙ.

After the automorphism the same recursion has t' > 2, and then t'ₙ grows: t'ₙ > 2
for every n ≥ 1.  But if Mⁿ = c·1, the determinant gives c² = 1 and the trace
gives tₙ = 2c, so tₙ² = 4 and t'ₙ² = 4.  This is impossible, so no power of M
is a multiple of the identity.

NO REAL NUMBERS NEEDED.  The proof below never leaves ℤ[τ].  The numbers
p - q τ  with p and q natural numbers become  p + q φ  under the automorphism,
and these are ≥ 0 because their coefficients are.  They are closed under sums
and products, because τ² = 1 - τ:

    (p - q τ)(r - s τ)  =  (p r + q s) - (p s + q r + q s) τ.

Call them the cone.  The proof uses M³, whose trace is  2 - 5τ,  so that
tr(M³) - 2 = -5τ is in the cone (it becomes 5φ).  Then all traces of the powers of
M³ are 2 plus a non-zero element of the cone, and the square of such a number is
never 4: it has a τ coefficient that is not zero.  A scalar power of M would give
a scalar power of M³.

The automorphism itself appears only to explain the cone: on ℤ[τ] it is the ring
map  a + b τ ↦ a - b φ  to ℤ[φ] (galois, galois-⊕, galois-⊗), it sends the cone
to the numbers p + q φ (galois-cone), and it sends t to 1 + φ and tr(M³) to 2 + 5φ.

THE SCALARS.  c ranges over the exact numbers ℤ[ζ].  Nothing is lost: if Mⁿ = c·1
for a complex number c, then c is an entry of Mⁿ, so it is in ℤ[ζ].

MAIN RESULTS.

    NoScalarPowers      a matrix of determinant 1 whose trace is 2 plus a non-zero
                        element of the cone has no power that is a scalar
    PowersOf            the same for M when M³ is such a matrix; then n ↦ Mⁿ is
                        injective, even up to scalars
    Rescaled            σ₀σ₁⁻¹ on the qubit of Braids.FibonacciGates
    Genuine             σ₀σ₁⁻¹ on the genuine unitary qubit of
                        Braids.FibonacciPentagonHexagon
    galois              the automorphism ζ ↦ ζ², on ℤ[τ]

    powers-not-scalar   Mⁿ ≠ c·1 for every n ≥ 1 and every number c
    powers-differ       Mᵐ = c·Mⁿ only when m = n
    infinitely-many-gates
                        n ↦ (σ₀σ₁⁻¹)ⁿ is an injective map from ℕ to the gates
                        that braids make; so there are infinitely many
-}
module Braids.FibonacciInfinitelyManyGates where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Structure
open import Cubical.Data.Empty as ⊥ using (⊥)
open import Cubical.Data.Int using (pos ; negsuc ; negsucNotpos)
open import Cubical.Data.Nat as ℕ using (ℕ ; zero ; suc ; +-suc ; ·-comm)
open import Cubical.Data.Nat.Order using (_≟_ ; lt ; eq ; gt)
open import Cubical.Data.Sigma
open import Cubical.Data.SumFin using (fzero ; fsuc)
open import Cubical.Data.List using (List ; [] ; _∷_)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Instances.Fast.Int using (ℤCommRing)
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁ ; ∣_∣₁)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Tactics.CommRingSolver

open import Braids.BraidGroup using (B)
open import Braids.Matrices
open import Braids.Quadratic
open import Braids.Programs using (Program ; over ; under ; ⟦_⟧)
open import Braids.Representations
import Braids.FibonacciGates as G
import Braids.Fibonacci as Fib
import Braids.FibonacciPentagonHexagon as PH

open G using (Real)

-- ---------------------------------------------------------------------------
-- The cone: p - q τ with natural numbers p and q
-- ---------------------------------------------------------------------------

Cone : Type
Cone = ℕ × ℕ

infixl 6 _+c_
infixl 7 _·c_

_+c_ _·c_ : Cone → Cone → Cone
x +c y = fst x ℕ.+ fst y , snd x ℕ.+ snd y
x ·c y = fst x ℕ.· fst y ℕ.+ snd x ℕ.· snd y
       , fst x ℕ.· snd y ℕ.+ snd x ℕ.· fst y ℕ.+ snd x ℕ.· snd y

private
  module Z = CommRingStr (snd ℤCommRing)

-- The number  p - q τ  of ℤ[τ].
⟦_⟧c : Cone → Real
⟦ p , q ⟧c = pos p , Z.- pos q

-- Identities of any commutative ring, used for ℤ.
module RingFacts (A : CommRing ℓ-zero) where
  open CommRingStr (snd A)

  neg+ : ∀ y z → - (y + z) ≡ (- y) + (- z)
  neg+ y z = solve! A

  times₁ : ∀ a b c d → a · c + b · d ≡ a · c + 1r · ((- b) · (- d))
  times₁ a b c d = solve! A

  times₂ : ∀ a b c d
    → - (a · d + b · c + b · d) ≡ a · (- d) + (- b) · c + (- 1r) · ((- b) · (- d))
  times₂ a b c d = solve! A

  galois₁ : ∀ a b c d → a · c + 1r · (b · d) ≡ a · c + 1r · ((- b) · (- d))
  galois₁ a b c d = solve! A

  galois₂ : ∀ a b c d
    → - (a · d + b · c + (- 1r) · (b · d)) ≡ a · (- d) + (- b) · c + 1r · ((- b) · (- d))
  galois₂ a b c d = solve! A

private
  module RF = RingFacts ℤCommRing
open RF

-- The cone is closed under sums and products.
⟦⟧c-+ : ∀ x y → ⟦ x +c y ⟧c ≡ ⟦ x ⟧c G.ℤτ.⊕ ⟦ y ⟧c
⟦⟧c-+ (p , q) (r , s) = ≡-× refl (neg+ (pos q) (pos s))

⟦⟧c-· : ∀ x y → ⟦ x ·c y ⟧c ≡ ⟦ x ⟧c G.ℤτ.⊗ ⟦ y ⟧c
⟦⟧c-· (p , q) (r , s) = ≡-× (times₁ (pos p) (pos q) (pos r) (pos s)) (times₂ (pos p) (pos q) (pos r) (pos s))

-- When the τ coefficient of x is not zero, neither is that of x².
square-τ : ∀ x m → snd x ≡ suc m → Σ[ j ∈ ℕ ] snd (x ·c x) ≡ suc j
square-τ x m e =
    fst x ℕ.· suc m ℕ.+ suc m ℕ.· fst x ℕ.+ (m ℕ.+ m ℕ.· suc m)
  , cong (λ z → fst x ℕ.· z ℕ.+ z ℕ.· fst x ℕ.+ z ℕ.· z) e
  ∙ +-suc (fst x ℕ.· suc m ℕ.+ suc m ℕ.· fst x) (m ℕ.+ m ℕ.· suc m)

-- ---------------------------------------------------------------------------
-- Two by two matrices: scalars, determinant, trace, powers
-- ---------------------------------------------------------------------------

module MatrixAlgebra (K : CommRing ℓ-zero) where
  open CommRingStr (snd K)
  open Matrices K

  infixl 7 _·ₘ_
  infixl 6 _-ₘ_

  _·ₘ_ : ⟨ K ⟩ → Matrix → Matrix
  c ·ₘ ((a , b) , (d , e)) = (c · a , c · b) , (c · d , c · e)

  _-ₘ_ : Matrix → Matrix → Matrix
  ((a , b) , (c , d)) -ₘ ((e , f) , (g , h)) = (a - e , b - f) , (c - g , d - h)

  det trace : Matrix → ⟨ K ⟩
  det ((a , b) , (c , d)) = a · d - b · c
  trace ((a , b) , (c , d)) = a + d

  -- The adjugate:  A ⋆ adj A = det A · 1.
  adj : Matrix → Matrix
  adj ((a , b) , (c , d)) = (d , - b) , (- c , a)

  infixr 8 _^_

  _^_ : ⟨ K ⟩ → ℕ → ⟨ K ⟩
  x ^ zero = 1r
  x ^ suc n = x · x ^ n

  -- pow M n is  M ⋆ M ⋆ ... ⋆ M,  n times.
  pow : Matrix → ℕ → Matrix
  pow M zero = one
  pow M (suc n) = M ⋆ pow M n

  private
    unit₁ : ∀ a c → 1r · a + 0r · c ≡ a
    unit₁ a c = solve! K

    unit₂ : ∀ a c → 0r · a + 1r · c ≡ c
    unit₂ a c = solve! K

    det⋆ : ∀ a b c d e f g h
      → (a · e + b · g) · (c · f + d · h) - (a · f + b · h) · (c · e + d · g)
      ≡ (a · d - b · c) · (e · h - f · g)
    det⋆ a b c d e f g h = solve! K

    det1 : 1r · 1r - 0r · 0r ≡ 1r
    det1 = solve! K

    det· : ∀ x a b c d → (x · a) · (x · d) - (x · b) · (x · c) ≡ x · x · (a · d - b · c)
    det· x a b c d = solve! K

    trace· : ∀ x a d → x · a + x · d ≡ x · (a + d)
    trace· x a d = solve! K

    pull : ∀ x a e b g → (x · a) · e + (x · b) · g ≡ x · (a · e + b · g)
    pull x a e b g = solve! K

    push : ∀ x a e b g → x · (a · e + b · g) ≡ a · (x · e) + b · (x · g)
    push x a e b g = solve! K

    scalar₁ : ∀ x a b → a · (x · 1r) + b · (x · 0r) ≡ x · a
    scalar₁ x a b = solve! K

    scalar₂ : ∀ x a b → a · (x · 0r) + b · (x · 1r) ≡ x · b
    scalar₂ x a b = solve! K

    adj₁ : ∀ a b c d → a · d + b · (- c) ≡ (a · d - b · c) · 1r
    adj₁ a b c d = solve! K

    adj₂ : ∀ a b c d → a · (- b) + b · a ≡ (a · d - b · c) · 0r
    adj₂ a b c d = solve! K

    adj₃ : ∀ a b c d → c · d + d · (- c) ≡ (a · d - b · c) · 0r
    adj₃ a b c d = solve! K

    adj₄ : ∀ a b c d → c · (- b) + d · a ≡ (a · d - b · c) · 1r
    adj₄ a b c d = solve! K

    -- Cayley–Hamilton, read on the trace of  (x N - 1) A.
    ch : ∀ x n₁ n₂ n₃ n₄ a b c d
      → (x · n₁ - 1r) · a + (x · n₂ - 0r) · c + ((x · n₃ - 0r) · b + (x · n₄ - 1r) · d)
      ≡ x · ((n₁ · a + n₂ · c) + (n₃ · b + n₄ · d)) - (a + d)
    ch x n₁ n₂ n₃ n₄ a b c d = solve! K

  one-⋆ : ∀ A → one ⋆ A ≡ A
  one-⋆ ((a , b) , (c , d)) = ≡-× (≡-× (unit₁ a c) (unit₁ b d)) (≡-× (unit₂ a c) (unit₂ b d))

  ⋆-one : ∀ A → A ⋆ one ≡ A
  ⋆-one (r , s) = ≡-× (*-one r) (*-one s)

  ⋆-assoc : ∀ A B C → A ⋆ B ⋆ C ≡ A ⋆ (B ⋆ C)
  ⋆-assoc (r , s) B C = sym (≡-× (*-⋆ r B C) (*-⋆ s B C))

  one-·ₘ : ∀ A → 1r ·ₘ A ≡ A
  one-·ₘ ((a , b) , (c , d)) = ≡-× (≡-× (·IdL a) (·IdL b)) (≡-× (·IdL c) (·IdL d))

  ·ₘ-·ₘ : ∀ x y A → x ·ₘ (y ·ₘ A) ≡ (x · y) ·ₘ A
  ·ₘ-·ₘ x y ((a , b) , (c , d)) = ≡-× (≡-× (·Assoc x y a) (·Assoc x y b)) (≡-× (·Assoc x y c) (·Assoc x y d))

  ·ₘ-⋆ : ∀ x A B → (x ·ₘ A) ⋆ B ≡ x ·ₘ (A ⋆ B)
  ·ₘ-⋆ x ((a , b) , (c , d)) ((e , f) , (g , h)) =
    ≡-× (≡-× (pull x a e b g) (pull x a f b h)) (≡-× (pull x c e d g) (pull x c f d h))

  ⋆-·ₘ : ∀ x A B → x ·ₘ (A ⋆ B) ≡ A ⋆ (x ·ₘ B)
  ⋆-·ₘ x ((a , b) , (c , d)) ((e , f) , (g , h)) =
    ≡-× (≡-× (push x a e b g) (push x a f b h)) (≡-× (push x c e d g) (push x c f d h))

  ⋆-scalar : ∀ x A → A ⋆ (x ·ₘ one) ≡ x ·ₘ A
  ⋆-scalar x ((a , b) , (c , d)) =
    ≡-× (≡-× (scalar₁ x a b) (scalar₂ x a b)) (≡-× (scalar₁ x c d) (scalar₂ x c d))

  ⋆-adj : ∀ A → A ⋆ adj A ≡ det A ·ₘ one
  ⋆-adj ((a , b) , (c , d)) = ≡-× (≡-× (adj₁ a b c d) (adj₂ a b c d)) (≡-× (adj₃ a b c d) (adj₄ a b c d))

  det-⋆ : ∀ A B → det (A ⋆ B) ≡ det A · det B
  det-⋆ ((a , b) , (c , d)) ((e , f) , (g , h)) = det⋆ a b c d e f g h

  det-one : det one ≡ 1r
  det-one = det1

  det-·ₘ : ∀ x A → det (x ·ₘ A) ≡ x · x · det A
  det-·ₘ x ((a , b) , (c , d)) = det· x a b c d

  trace-one : trace one ≡ 1r + 1r
  trace-one = refl

  trace-·ₘ : ∀ x A → trace (x ·ₘ A) ≡ x · trace A
  trace-·ₘ x ((a , b) , (c , d)) = trace· x a d

  -- If N² = x N - 1, then  tr(N N A) = x tr(N A) - tr A.
  trace-ch : ∀ x N A → N ⋆ N ≡ x ·ₘ N -ₘ one
    → trace (N ⋆ (N ⋆ A)) ≡ x · trace (N ⋆ A) - trace A
  trace-ch x N A h =
      cong trace (sym (⋆-assoc N N A) ∙ cong (_⋆ A) h)
    ∙ expand N A
    where
    expand : ∀ N A → trace ((x ·ₘ N -ₘ one) ⋆ A) ≡ x · trace (N ⋆ A) - trace A
    expand ((n₁ , n₂) , (n₃ , n₄)) ((a , b) , (c , d)) = ch x n₁ n₂ n₃ n₄ a b c d

  -- Powers.  The exponents are written out, as Agda would not infer them.
  pow-+ : ∀ M m n → pow M (m ℕ.+ n) ≡ pow M m ⋆ pow M n
  pow-+ M zero n = sym (one-⋆ (pow M n))
  pow-+ M (suc m) n = cong (M ⋆_) (pow-+ M m n) ∙ sym (⋆-assoc M (pow M m) (pow M n))

  pow-pow : ∀ M m n → pow (pow M m) n ≡ pow M (n ℕ.· m)
  pow-pow M m zero = refl
  pow-pow M m (suc n) = cong (pow M m ⋆_) (pow-pow M m n) ∙ sym (pow-+ M m (n ℕ.· m))

  pow-scalar : ∀ x n → pow (x ·ₘ one) n ≡ (x ^ n) ·ₘ one
  pow-scalar x zero = sym (one-·ₘ one)
  pow-scalar x (suc n) =
      cong (x ·ₘ one ⋆_) (pow-scalar x n)
    ∙ ·ₘ-⋆ x one ((x ^ n) ·ₘ one)
    ∙ cong (x ·ₘ_) (one-⋆ _)
    ∙ ·ₘ-·ₘ x (x ^ n) one

  det-pow : ∀ M → det M ≡ 1r → ∀ n → det (pow M n) ≡ 1r
  det-pow M h zero = det-one
  det-pow M h (suc n) = det-⋆ M (pow M n) ∙ cong₂ _·_ h (det-pow M h n) ∙ ·IdR 1r

  -- With determinant 1, a scaled matrix equal to 1 is a scalar.
  scaled-one : ∀ x A → det A ≡ 1r → x ·ₘ A ≡ one → A ≡ x ·ₘ one
  scaled-one x A dA h =
      sym (one-·ₘ A)
    ∙ cong (_·ₘ A) (sym xx)
    ∙ sym (·ₘ-·ₘ x x A)
    ∙ cong (x ·ₘ_) h
    where
    xx : x · x ≡ 1r
    xx = sym (·IdR (x · x)) ∙ cong (x · x ·_) (sym dA) ∙ sym (det-·ₘ x A) ∙ cong det h ∙ det-one

-- ---------------------------------------------------------------------------
-- No power is a scalar
-- ---------------------------------------------------------------------------

-- K is a ring that contains ℤ[τ] by ι, and N is a matrix over K with determinant
-- 1 and trace  2 + (p - (q + 1) τ).  So the trace is 2 plus a non-zero element of
-- the cone.
module NoScalarPowers (K : CommRing ℓ-zero) (open CommRingStr (snd K))
  (ι : Real → ⟨ K ⟩)
  (ι-+ : ∀ x y → ι (x G.ℤτ.⊕ y) ≡ ι x + ι y)
  (ι-· : ∀ x y → ι (x G.ℤτ.⊗ y) ≡ ι x · ι y)
  (ι-1 : ι (pos 1 , pos 0) ≡ 1r)
  (ι-injective : ∀ x y → ι x ≡ ι y → x ≡ y)
  (open Matrices K) (open MatrixAlgebra K)
  (N : Matrix) (p q : ℕ)
  (det-N : det N ≡ 1r)
  (trace-N : trace N ≡ ι ⟦ (2 , 0) +c (p , suc q) ⟧c)
  (cayley-hamilton : N ⋆ N ≡ ι ⟦ (2 , 0) +c (p , suc q) ⟧c ·ₘ N -ₘ one)
  where

  s : Cone
  s = p , suc q

  private
    ιc : Cone → ⟨ K ⟩
    ιc x = ι ⟦ x ⟧c

    ιc-+ : ∀ x y → ιc (x +c y) ≡ ιc x + ιc y
    ιc-+ x y = cong ι (⟦⟧c-+ x y) ∙ ι-+ ⟦ x ⟧c ⟦ y ⟧c

    ιc-· : ∀ x y → ιc (x ·c y) ≡ ιc x · ιc y
    ιc-· x y = cong ι (⟦⟧c-· x y) ∙ ι-· ⟦ x ⟧c ⟦ y ⟧c

    two four : ⟨ K ⟩
    two = 1r + 1r
    four = two + two

    ιc-two : ιc (2 , 0) ≡ two
    ιc-two = ι-+ (pos 1 , pos 0) (pos 1 , pos 0) ∙ cong₂ _+_ ι-1 ι-1

    ιc-four : ιc (4 , 0) ≡ four
    ιc-four = ι-+ (pos 2 , pos 0) (pos 2 , pos 0) ∙ cong₂ _+_ ιc-two ιc-two

    t : ⟨ K ⟩
    t = ιc ((2 , 0) +c s)

    t-split : t ≡ two + ιc s
    t-split = ιc-+ (2 , 0) s ∙ cong (_+ ιc s) ιc-two

  -- The traces of the powers of N, as 2 plus elements of the cone.  T n is the
  -- trace of Nⁿ, and D n is the step from T n to T (n + 1):
  --
  --     T (n + 1)  =  T n + D n,       D (n + 1)  =  s T (n + 1) + D n,
  --
  -- where s = tr N - 2.  Every term is in the cone, so nothing gets smaller.
  step : Cone × Cone → Cone × Cone
  step x = fst x +c snd x , s ·c (fst x +c snd x) +c snd x

  seq : ℕ → Cone × Cone
  seq zero = (2 , 0) , s
  seq (suc n) = step (seq n)

  T D : ℕ → Cone
  T n = fst (seq n)
  D n = snd (seq n)

  private
    tr : ℕ → ⟨ K ⟩
    tr n = trace (pow N n)

    tr-step : ∀ n → tr (suc (suc n)) ≡ t · tr (suc n) - tr n
    tr-step n = trace-ch t N (pow N n) cayley-hamilton

    back : ∀ y → y ≡ (1r + 1r + y) - (1r + 1r)
    back y = solve! K

    add-back : ∀ a b → a + (b - a) ≡ b
    add-back a b = solve! K

    next : ∀ σ a b → σ · b + (b - a) ≡ ((1r + 1r + σ) · b - a) - b
    next σ a b = solve! K

  -- THEOREM.  T n is the trace of Nⁿ, and D n is  tr Nⁿ⁺¹ - tr Nⁿ.
  traces : ∀ n → (ιc (T n) ≡ tr n) × (ιc (D n) ≡ tr (suc n) - tr n)
  traces zero = ιc-two
    , back (ιc s) ∙ cong (_- two) (sym (cong trace (⋆-one N) ∙ trace-N ∙ t-split))
  traces (suc n) = hT' , hD'
    where
    hT = fst (traces n)
    hD = snd (traces n)

    hT' : ιc (T n +c D n) ≡ tr (suc n)
    hT' = ιc-+ (T n) (D n) ∙ cong₂ _+_ hT hD ∙ add-back (tr n) (tr (suc n))

    hD' : ιc (s ·c (T n +c D n) +c D n) ≡ tr (suc (suc n)) - tr (suc n)
    hD' = ιc-+ (s ·c (T n +c D n)) (D n)
      ∙ cong₂ _+_ (ιc-· s (T n +c D n) ∙ cong (ιc s ·_) hT') hD
      ∙ next (ιc s) (tr n) (tr (suc n))
      ∙ cong (λ z → (z · tr (suc n) - tr n) - tr (suc n)) (sym t-split)
      ∙ cong (_- tr (suc n)) (sym (tr-step n))

  -- The τ coefficients of D n and of T (n + 1) are not zero.
  D-τ : ∀ n → Σ[ m ∈ ℕ ] snd (D n) ≡ suc m
  D-τ zero = q , refl
  D-τ (suc n) = snd (s ·c T (suc n)) ℕ.+ fst (D-τ n)
    , cong (snd (s ·c T (suc n)) ℕ.+_) (snd (D-τ n)) ∙ +-suc (snd (s ·c T (suc n))) (fst (D-τ n))

  T-τ : ∀ n → Σ[ m ∈ ℕ ] snd (T (suc n)) ≡ suc m
  T-τ n = snd (T n) ℕ.+ fst (D-τ n)
    , cong (snd (T n) ℕ.+_) (snd (D-τ n)) ∙ +-suc (snd (T n)) (fst (D-τ n))

  private
    square : ∀ y x → x · x ≡ 1r → x · y ≡ two → y · y ≡ four
    square y x xx xy =
        sym (·IdR (y · y)) ∙ cong (y · y ·_) (sym xx) ∙ swap y x ∙ cong₂ _·_ xy xy ∙ twice
      where
      swap : ∀ y x → y · y · (x · x) ≡ (x · y) · (x · y)
      swap y x = solve! K

      twice : (1r + 1r) · (1r + 1r) ≡ (1r + 1r) + (1r + 1r)
      twice = solve! K

  -- THEOREM.  No multiple of a power Nᵏ⁺¹ is the identity.
  no-scaled-power : ∀ k x → x ·ₘ pow N (suc k) ≡ one → ⊥
  no-scaled-power k x h =
    negsucNotpos (fst sq) 0 (cong (λ z → Z.- pos z) (sym (snd sq)) ∙ cong snd same)
    where
    X = pow N (suc k)

    xx : x · x ≡ 1r
    xx = sym (·IdR (x · x)) ∙ cong (x · x ·_) (sym (det-pow N det-N (suc k)))
       ∙ sym (det-·ₘ x X) ∙ cong det h ∙ det-one

    xy : x · tr (suc k) ≡ two
    xy = sym (trace-·ₘ x X) ∙ cong trace h

    sq = square-τ (T (suc k)) (fst (T-τ k)) (snd (T-τ k))

    -- tr(Nᵏ⁺¹)² = 4, read in the cone.
    same : ⟦ T (suc k) ·c T (suc k) ⟧c ≡ ⟦ 4 , 0 ⟧c
    same = ι-injective _ _
      ( ιc-· (T (suc k)) (T (suc k))
      ∙ cong₂ _·_ (fst (traces (suc k))) (fst (traces (suc k)))
      ∙ square (tr (suc k)) x xx xy
      ∙ sym ιc-four)

  -- THEOREM.  No power Nᵏ⁺¹ is a scalar.
  no-scalar-power : ∀ k x → pow N (suc k) ≡ x ·ₘ one → ⊥
  no-scalar-power k x h =
    no-scaled-power k x (cong (x ·ₘ_) h ∙ ·ₘ-·ₘ x x one ∙ cong (_·ₘ one) xx ∙ one-·ₘ one)
    where
    xx : x · x ≡ 1r
    xx = sym (·IdR (x · x)) ∙ cong (x · x ·_) (sym det-one) ∙ sym (det-·ₘ x one)
       ∙ cong det (sym h) ∙ det-pow N det-N (suc k)

-- ---------------------------------------------------------------------------
-- The powers of M, when M³ is such a matrix
-- ---------------------------------------------------------------------------

module PowersOf (K : CommRing ℓ-zero) (open CommRingStr (snd K))
  (ι : Real → ⟨ K ⟩)
  (ι-+ : ∀ x y → ι (x G.ℤτ.⊕ y) ≡ ι x + ι y)
  (ι-· : ∀ x y → ι (x G.ℤτ.⊗ y) ≡ ι x · ι y)
  (ι-1 : ι (pos 1 , pos 0) ≡ 1r)
  (ι-injective : ∀ x y → ι x ≡ ι y → x ≡ y)
  (open Matrices K) (open MatrixAlgebra K)
  (M : Matrix) (p q : ℕ)
  (det-M : det M ≡ 1r)
  (trace-M³ : trace (pow M 3) ≡ ι ⟦ (2 , 0) +c (p , suc q) ⟧c)
  (cayley-hamilton : pow M 3 ⋆ pow M 3 ≡ ι ⟦ (2 , 0) +c (p , suc q) ⟧c ·ₘ pow M 3 -ₘ one)
  where

  private
    module N = NoScalarPowers K ι ι-+ ι-· ι-1 ι-injective
      (pow M 3) p q (det-pow M det-M 3) trace-M³ cayley-hamilton

    adj-pow : ∀ n → pow M n ⋆ adj (pow M n) ≡ one
    adj-pow n = ⋆-adj (pow M n) ∙ cong (_·ₘ one) (det-pow M det-M n) ∙ one-·ₘ one

  -- THEOREM.  No power Mⁿ, n ≥ 1, is a scalar.  If Mⁿ were c·1, then (M³)ⁿ would
  -- be c³·1.
  powers-not-scalar : ∀ n x → pow M (suc n) ≡ x ·ₘ one → ⊥
  powers-not-scalar n x h = N.no-scalar-power n (x ^ 3)
    ( pow-pow M 3 (suc n)
    ∙ cong (pow M) (·-comm (suc n) 3)
    ∙ sym (pow-pow M (suc n) 3)
    ∙ cong (λ A → pow A 3) h
    ∙ pow-scalar x 3)

  -- THEOREM.  Different powers of M are different gates, even up to a scalar.
  powers-differ : ∀ m n x → pow M m ≡ x ·ₘ pow M n → m ≡ n
  powers-differ m n x h with m ≟ n
  ... | eq e = e
  ... | lt (k , e) = ⊥.rec (powers-not-scalar k x
          (scaled-one x P (det-pow M det-M (suc k)) xP))
    where
    A = pow M m
    P = pow M (suc k)

    -- Mⁿ = Mᵏ⁺¹ Mᵐ, so  Mᵐ = x Mᵏ⁺¹ Mᵐ,  and x Mᵏ⁺¹ = 1.
    h' : A ≡ x ·ₘ (P ⋆ A)
    h' = h ∙ cong (λ z → x ·ₘ pow M z) (sym (sym (+-suc k m) ∙ e)) ∙ cong (x ·ₘ_) (pow-+ M (suc k) m)

    xP : x ·ₘ P ≡ one
    xP = cong (x ·ₘ_) (sym (⋆-one P))
       ∙ cong (λ Z → x ·ₘ (P ⋆ Z)) (sym (adj-pow m))
       ∙ cong (x ·ₘ_) (sym (⋆-assoc P A (adj A)))
       ∙ sym (·ₘ-⋆ x (P ⋆ A) (adj A))
       ∙ cong (_⋆ adj A) (sym h')
       ∙ adj-pow m
  ... | gt (k , e) = ⊥.rec (powers-not-scalar k x Px)
    where
    A = pow M n
    P = pow M (suc k)

    -- Mᵐ = Mᵏ⁺¹ Mⁿ, so  Mᵏ⁺¹ Mⁿ = x Mⁿ,  and Mᵏ⁺¹ = x·1.
    h' : P ⋆ A ≡ x ·ₘ A
    h' = sym (pow-+ M (suc k) n) ∙ cong (pow M) (sym (+-suc k n) ∙ e) ∙ h

    Px : P ≡ x ·ₘ one
    Px = sym (⋆-one P)
       ∙ cong (P ⋆_) (sym (adj-pow n))
       ∙ sym (⋆-assoc P A (adj A))
       ∙ cong (_⋆ adj A) h'
       ∙ ·ₘ-⋆ x A (adj A)
       ∙ cong (x ·ₘ_) (adj-pow n)

  -- THEOREM.  n ↦ Mⁿ is injective.
  powers-injective : ∀ m n → pow M m ≡ pow M n → m ≡ n
  powers-injective m n h = powers-differ m n 1r (h ∙ sym (one-·ₘ (pow M n)))

-- ---------------------------------------------------------------------------
-- The automorphism ζ ↦ ζ², on the real numbers ℤ[τ]
-- ---------------------------------------------------------------------------

-- ℤ[φ] with φ² = φ + 1.
module ℤφ = Quadratic ℤCommRing (pos 1) (pos 1)

-- ζ ↦ ζ² sends τ = ζ + ζ⁻¹ to ζ² + ζ⁻² = -φ.  On ℤ[τ] this is the ring map
-- a + b τ ↦ a - b φ.
galois : Real → ℤφ.Carrier
galois (a , b) = a , Z.- b

galois-⊕ : ∀ x y → galois (x G.ℤτ.⊕ y) ≡ galois x ℤφ.⊕ galois y
galois-⊕ (a , b) (c , d) = ≡-× refl (neg+ b d)

galois-⊗ : ∀ x y → galois (x G.ℤτ.⊗ y) ≡ galois x ℤφ.⊗ galois y
galois-⊗ (a , b) (c , d) = ≡-× (galois₁ a b c d) (galois₂ a b c d)

-- The cone goes to  p + q φ,  numbers with natural coefficients.
galois-cone : ∀ x → galois ⟦ x ⟧c ≡ (pos (fst x) , pos (snd x))
galois-cone (p , q) = ≡-× refl (-Involutive (pos q))
  where open import Cubical.Data.Int using (-Involutive)

-- ---------------------------------------------------------------------------
-- σ₀σ₁⁻¹ on the qubit of Braids.FibonacciGates
-- ---------------------------------------------------------------------------

σ₀σ₁⁻¹ : Program 2
σ₀σ₁⁻¹ = over fzero ∷ under (fsuc fzero) ∷ []

β : B 2
β = ⟦ σ₀σ₁⁻¹ ⟧

-- βⁿ
β^ : ℕ → B 2
β^ zero = refl
β^ (suc n) = β ∙ β^ n

module Rescaled where
  open CommRingStr (snd G.ℤζ.ring)
  open Matrices G.ℤζ.ring
  open MatrixAlgebra G.ℤζ.ring

  M : Matrix
  M = G.gate fzero ⋆ G.gate⁻¹ (fsuc fzero)

  M-runs : Fib.runMatrix σ₀σ₁⁻¹ ≡ M
  M-runs = refl

  det-M : det M ≡ 1r
  det-M = refl

  -- The trace of M is  1 - τ = τ²,  and the automorphism sends it to  1 + φ = φ².
  trace-M : trace M ≡ G.ℤζ.embed (pos 1 , negsuc 0)
  trace-M = refl

  galois-trace-M : galois (pos 1 , negsuc 0) ≡ (pos 1 , pos 1)
  galois-trace-M = refl

  -- The trace of M³ is  2 - 5τ,  which goes to  2 + 5φ.
  trace-M³ : trace (pow M 3) ≡ G.ℤζ.embed ⟦ (2 , 0) +c (0 , 5) ⟧c
  trace-M³ = refl

  galois-trace-M³ : galois ⟦ (2 , 0) +c (0 , 5) ⟧c ≡ (pos 2 , pos 5)
  galois-trace-M³ = refl

  cayley-hamilton : pow M 3 ⋆ pow M 3 ≡ G.ℤζ.embed ⟦ (2 , 0) +c (0 , 5) ⟧c ·ₘ pow M 3 -ₘ one
  cayley-hamilton = refl

  open PowersOf G.ℤζ.ring G.ℤζ.embed
    (λ x y → sym (G.ℤζ.embed-⊕ x y)) (λ x y → sym (G.ℤζ.embed-⊗ x y)) refl
    (λ x y → cong fst) M 0 4 det-M trace-M³ cayley-hamilton public

  matrix-β^ : ∀ n → Fib.matrix (β^ n) ≡ pow M n
  matrix-β^ zero = sym (Fib.runMatrix-correct [])
  matrix-β^ (suc n) = Fib.matrix-∙ β (β^ n)
    ∙ cong₂ _⋆_ (sym (Fib.runMatrix-correct σ₀σ₁⁻¹) ∙ M-runs) (matrix-β^ n)

  -- The gates that braids make.
  BraidGate : Type
  BraidGate = Σ[ X ∈ Matrix ] ∥ Σ[ b ∈ B 2 ] Fib.matrix b ≡ X ∥₁

  gates : ℕ → BraidGate
  gates n = pow M n , ∣ β^ n , matrix-β^ n ∣₁

  -- THEOREM.  n ↦ (σ₀σ₁⁻¹)ⁿ gives infinitely many different gates.
  infinitely-many-gates : ∀ m n → gates m ≡ gates n → m ≡ n
  infinitely-many-gates m n h = powers-injective m n (cong fst h)

  -- THEOREM.  They are different even up to a global phase.
  braid-powers-differ : ∀ m n x → Fib.matrix (β^ m) ≡ x ·ₘ Fib.matrix (β^ n) → m ≡ n
  braid-powers-differ m n x h =
    powers-differ m n x (sym (matrix-β^ m) ∙ h ∙ cong (x ·ₘ_) (matrix-β^ n))

  -- THEOREM.  No power of σ₀σ₁⁻¹ acts as a scalar.
  braid-powers-not-scalar : ∀ n x → Fib.matrix (β^ (suc n)) ≡ x ·ₘ one → ⊥
  braid-powers-not-scalar n x h = powers-not-scalar n x (sym (matrix-β^ (suc n)) ∙ h)

-- ---------------------------------------------------------------------------
-- σ₀σ₁⁻¹ on the genuine unitary qubit
-- ---------------------------------------------------------------------------

module Genuine where
  private
    module Q = PH.GenuineQubit
    module K = PH.ℤτsζ
  open CommRingStr (snd K.ring)
  open Matrices K.ring
  open MatrixAlgebra K.ring

  open Representation K.ring Q.gate Q.gate⁻¹ Q.right-inverse Q.left-inverse
    Q.gate-commute Q.gate-braid using (matrix ; matrix-∙ ; runMatrix ; runMatrix-correct)

  ι : Real → K.Carrier
  ι x = K.embed (PH.ℤτs.embed x)

  ι-+ : ∀ x y → ι (x G.ℤτ.⊕ y) ≡ ι x + ι y
  ι-+ x y = cong K.embed (sym (PH.ℤτs.embed-⊕ x y)) ∙ sym (K.embed-⊕ (PH.ℤτs.embed x) (PH.ℤτs.embed y))

  ι-· : ∀ x y → ι (x G.ℤτ.⊗ y) ≡ ι x · ι y
  ι-· x y = cong K.embed (sym (PH.ℤτs.embed-⊗ x y)) ∙ sym (K.embed-⊗ (PH.ℤτs.embed x) (PH.ℤτs.embed y))

  M : Matrix
  M = Q.gate fzero ⋆ Q.gate⁻¹ (fsuc fzero)

  M-runs : runMatrix σ₀σ₁⁻¹ ≡ M
  M-runs = refl

  det-M : det M ≡ 1r
  det-M = refl

  -- The traces do not depend on the basis.
  trace-M : trace M ≡ ι (pos 1 , negsuc 0)
  trace-M = refl

  trace-M³ : trace (pow M 3) ≡ ι ⟦ (2 , 0) +c (0 , 5) ⟧c
  trace-M³ = refl

  cayley-hamilton : pow M 3 ⋆ pow M 3 ≡ ι ⟦ (2 , 0) +c (0 , 5) ⟧c ·ₘ pow M 3 -ₘ one
  cayley-hamilton = refl

  open PowersOf K.ring ι ι-+ ι-· refl (λ x y h → cong fst (cong fst h))
    M 0 4 det-M trace-M³ cayley-hamilton public

  matrix-β^ : ∀ n → matrix (β^ n) ≡ pow M n
  matrix-β^ zero = sym (runMatrix-correct [])
  matrix-β^ (suc n) = matrix-∙ β (β^ n)
    ∙ cong₂ _⋆_ (sym (runMatrix-correct σ₀σ₁⁻¹) ∙ M-runs) (matrix-β^ n)

  -- THEOREM.  On the genuine qubit too, the powers of σ₀σ₁⁻¹ are different gates,
  -- even up to a global phase, and none of them is a scalar.
  braid-powers-differ : ∀ m n x → matrix (β^ m) ≡ x ·ₘ matrix (β^ n) → m ≡ n
  braid-powers-differ m n x h =
    powers-differ m n x (sym (matrix-β^ m) ∙ h ∙ cong (x ·ₘ_) (matrix-β^ n))

  braid-powers-not-scalar : ∀ n x → matrix (β^ (suc n)) ≡ x ·ₘ one → ⊥
  braid-powers-not-scalar n x h = powers-not-scalar n x (sym (matrix-β^ (suc n)) ∙ h)

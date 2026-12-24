{-
The Fibonacci anyons are consistent: their F and R symbols satisfy the pentagon
and the two hexagon equations, so they form a braided fusion category.

THE LABELS.  There are two kinds of particle, 1 and τ, and they fuse by

    1 × 1 = 1        1 × τ = τ × 1 = τ        τ × τ = 1 + τ.

THE F SYMBOLS.  Fusing a, b, c to d, first a with b (to e) and then with c, is a
basis of states.  Fusing b with c first (to f) is another basis, and

    [F^{abc}_d]_{ef}

is the change of basis.  For Fibonacci anyons, with φ = (1 + √5)/2 and
φ⁻¹ = φ - 1 = (√5 - 1)/2,

                    / φ⁻¹     √φ⁻¹ \
    F^{τττ}_τ   =   |              |
                    \ √φ⁻¹    -φ⁻¹ /

and every other F is 1 when all four fusions are allowed.  When a fusion is not
allowed the F symbol is 0.

THE R SYMBOLS.  Swapping a and b counterclockwise, when they fuse to c, multiplies
the state by R^{ab}_c.  Here  R^{ττ}_1 = e^(-4πi/5),  R^{ττ}_τ = e^(3πi/5),  and
every other allowed R is 1.  With ζ = e^(2πi/5) these are ζ³ and -ζ⁴.

This is the data of Nayak, Simon, Stern, Freedman and Das Sarma, "Non-Abelian
anyons and topological quantum computation", Rev. Mod. Phys. 80 (2008), and of
Bonderson's thesis (Caltech, 2007).  The complex conjugate R is the mirror image
theory; it satisfies the same equations.

THE EQUATIONS, in the form of Bonderson's thesis.  For all labels
a b c d e f g k l,

  pentagon     [F^{fcd}_e]_{gl} [F^{abl}_e]_{fk}
                 =  Σ_h [F^{abc}_g]_{fh} [F^{ahd}_e]_{gk} [F^{bcd}_k]_{hl}

  hexagon      R^{ca}_e [F^{acb}_d]_{eg} R^{cb}_g
                 =  Σ_f [F^{cab}_d]_{ef} R^{cf}_d [F^{abc}_d]_{fg}

  hexagon⁻¹    the same with each R^{xy}_z replaced by (R^{yx}_z)⁻¹.

The pentagon says that the two ways of reassociating four anyons agree, and the
hexagons say that braiding is compatible with fusion.  Each side is an entry of a
change of basis, and a basis state exists only when all its fusions are allowed;
this is why an F or R symbol with a fusion that is not allowed is 0, and why the
equations hold for every choice of labels.  With two labels these are
2⁹ = 512 and 2 · 2⁶ = 128 equations of numbers.  Below they are stated exactly
as above, for every label, and Agda checks every one of them by computing both
sides.  So nothing is left out by choosing which cases matter.

For the record, here are the equations that are not of the form 0 = 0 or x = x.
Write F₁₁, F₁τ, Fτ₁, Fττ for the entries of F^{τττ}_τ and R₁, Rτ for R^{ττ}_1,
R^{ττ}_τ.  All of them have a = b = c = τ.

  pentagon     F₁₁² + F₁τ Fτ₁ = 1           F₁τ Fτ₁ + Fττ² = 1
               F₁₁ F₁τ + F₁τ Fττ = 0        F₁₁ Fτ₁ + Fτ₁ Fττ = 0      (F² = 1)
               F₁τ Fτ₁ = F₁₁                F₁₁² + F₁τ Fτ₁ Fττ = 0
               F₁τ = F₁₁ F₁τ + F₁τ Fττ²     Fτ₁ = F₁₁ Fτ₁ + Fτ₁ Fττ²
               Fττ² = F₁τ Fτ₁ + Fττ³
  hexagon      Rτ² = R₁                    (total charge 1)
               R F R = F R' F,  R = diag(R₁, Rτ), R' = diag(1, Rτ)
                                           (total charge τ, four entries)

THE NUMBERS.  Everything is computed exactly, in

    ℤ[φ⁻¹, √φ⁻¹, ζ]    with   (φ⁻¹)² = 1 - φ⁻¹,   (√φ⁻¹)² = φ⁻¹,   ζ² = φ⁻¹ ζ - 1,

so each number is eight integers.  Sending √φ⁻¹ to the positive square root and
ζ to e^(2πi/5) is a ring homomorphism to ℂ, because these complex numbers satisfy
the same three equations, and it takes the data above to the data of the papers.
So the equations hold for the genuine F and R symbols.  (This last step is on
paper: the repository has no complex numbers.)

THE OTHER GAUGE.  Braids.FibonacciGates avoids √φ⁻¹: it measures the second
amplitude in units of √φ⁻¹, so its F is  ((φ⁻¹ , 1) , (φ⁻¹ , -φ⁻¹)).  This is the
genuine data after rescaling the fusion vertex τ × τ → 1 by u = 1/√φ⁻¹, a gauge
transformation.  Every F and R symbol picks up a product of vertex factors, and in
each equation every term picks up the same product, so gauge transformations
preserve the equations.  We do not rely on this: the equations are checked
directly in that gauge too, and the gauge transformation itself is checked.

MAIN RESULTS.

    genuine-pentagon, genuine-hexagon, genuine-hexagon⁻¹    the genuine data
    rescaled-pentagon, rescaled-hexagon, rescaled-hexagon⁻¹ the data of
                                                            Braids.FibonacciGates
    gauge-F, gauge-R            the second is a gauge transformation of the first

  in GenuineQubit and RescaledQubit, for the qubit with total charge τ:

    F²≡one                      F is its own inverse, by the pentagon
    F-unitary, R-unitary        F and R are unitary
    braid-from-hexagon          σ₀ = R and σ₁ = F R F satisfy the braid relation,
                                derived from the pentagon and the hexagon
    braids-are-unitary          braids act on the genuine qubit by unitary matrices
    rescaled-gates              the gates of Braids.FibonacciGates are the genuine
                                gates in the rescaled basis
    same-as-gate-braid          the braid relation of Braids.FibonacciGates, checked
                                there by computing, is the one derived here
-}
module Braids.FibonacciPentagonHexagon where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure
open import Cubical.Data.Bool using (Bool ; true ; false ; _and_ ; Dec→Bool ; false≢true)
import Cubical.Data.Empty as ⊥
open import Cubical.Data.Int using (pos ; negsuc ; discreteℤ)
open import Cubical.Data.Sigma
open import Cubical.Data.SumFin using (Fin ; fzero ; fsuc)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.CommRing
open import Cubical.Relation.Nullary using (Discrete ; Dec ; yes ; no)
open import Cubical.Tactics.CommRingSolver

open import Braids.AdjacentSwaps using (Far ; Adj)
open import Braids.Matrices
open import Braids.Quadratic
open import Braids.Representations
import Braids.FibonacciGates as G

-- ---------------------------------------------------------------------------
-- Labels and fusion
-- ---------------------------------------------------------------------------

data Label : Type where
  𝟏 τ : Label

is𝟏 isτ : Label → Bool
is𝟏 𝟏 = true
is𝟏 τ = false
isτ 𝟏 = false
isτ τ = true

-- allowed a b c  says that c is an outcome of fusing a with b.
allowed : Label → Label → Label → Bool
allowed 𝟏 𝟏 c = is𝟏 c
allowed 𝟏 τ c = isτ c
allowed τ 𝟏 c = isτ c
allowed τ τ c = true

-- ---------------------------------------------------------------------------
-- Checking a statement about every label, by computation
-- ---------------------------------------------------------------------------

∀? : {P : Label → Type} → (∀ x → Dec (P x)) → Dec (∀ x → P x)
∀? {P} d = both (d 𝟏) (d τ)
  where
  both : Dec (P 𝟏) → Dec (P τ) → Dec (∀ x → P x)
  both (yes p) (yes q) = yes λ { 𝟏 → p ; τ → q }
  both (no ¬p) _ = no λ h → ¬p (h 𝟏)
  both (yes _) (no ¬q) = no λ h → ¬q (h τ)

-- When the test computes to true, Agda accepts refl as the last argument.
decide : {A : Type} (d : Dec A) → Dec→Bool d ≡ true → A
decide (yes a) _ = a
decide (no _) p = ⊥.rec (false≢true p)

private
  -- The library's version for pairs uses transport, which is slow to run.
  pairs : {A : Type} → Discrete A → Discrete (A × A)
  pairs d (x , y) (z , w) = both (d x z) (d y w)
    where
    both : Dec (x ≡ z) → Dec (y ≡ w) → Dec ((x , y) ≡ (z , w))
    both (yes p) (yes q) = yes (≡-× p q)
    both (no ¬p) _ = no λ h → ¬p (cong fst h)
    both (yes _) (no ¬q) = no λ h → ¬q (cong snd h)

-- ---------------------------------------------------------------------------
-- F and R symbols, and the equations, for any choice of the numbers
-- ---------------------------------------------------------------------------

-- The numbers are the four entries of F^{τττ}_τ, the two phases R^{ττ}_1 and
-- R^{ττ}_τ, and their inverses.
module FibonacciData (K : CommRing ℓ-zero) (open CommRingStr (snd K))
  (F₁₁ F₁τ Fτ₁ Fττ R₁ Rτ R₁⁻¹ Rτ⁻¹ : ⟨ K ⟩) where

  only : Bool → ⟨ K ⟩ → ⟨ K ⟩
  only true x = x
  only false _ = 0r

  sum : (Label → ⟨ K ⟩) → ⟨ K ⟩
  sum x = x 𝟏 + x τ

  private
    F-entry : (a b c d e f : Label) → ⟨ K ⟩
    F-entry τ τ τ τ 𝟏 𝟏 = F₁₁
    F-entry τ τ τ τ 𝟏 τ = F₁τ
    F-entry τ τ τ τ τ 𝟏 = Fτ₁
    F-entry τ τ τ τ τ τ = Fττ
    F-entry _ _ _ _ _ _ = 1r

    R-entry R⁻¹-entry : (a b c : Label) → ⟨ K ⟩
    R-entry τ τ 𝟏 = R₁
    R-entry τ τ τ = Rτ
    R-entry _ _ _ = 1r
    R⁻¹-entry τ τ 𝟏 = R₁⁻¹
    R⁻¹-entry τ τ τ = Rτ⁻¹
    R⁻¹-entry _ _ _ = 1r

  -- F a b c d e f  is  [F^{abc}_d]_{ef}.
  F : (a b c d e f : Label) → ⟨ K ⟩
  F a b c d e f =
    only (allowed a b e and allowed e c d and allowed b c f and allowed a f d)
         (F-entry a b c d e f)

  -- R a b c  is  R^{ab}_c,  and  R⁻¹ a b c  is its inverse.
  R R⁻¹ : (a b c : Label) → ⟨ K ⟩
  R a b c = only (allowed a b c) (R-entry a b c)
  R⁻¹ a b c = only (allowed a b c) (R⁻¹-entry a b c)

  Pentagon Hexagon Hexagon⁻¹ Inverses : Type
  Pentagon = ∀ a b c d e f g k l
    → F f c d e g l · F a b l e f k
    ≡ sum λ h → F a b c g f h · F a h d e g k · F b c d k h l
  Hexagon = ∀ a b c d e g
    → R c a e · F a c b d e g · R c b g
    ≡ sum λ f → F c a b d e f · R c f d · F a b c d f g
  Hexagon⁻¹ = ∀ a b c d e g
    → R⁻¹ a c e · F a c b d e g · R⁻¹ b c g
    ≡ sum λ f → F c a b d e f · R⁻¹ f c d · F a b c d f g
  Inverses = ∀ a b c → R a b c · R⁻¹ a b c ≡ only (allowed a b c) 1r

  module Decide (_≟_ : Discrete ⟨ K ⟩) where
    pentagon? : Dec Pentagon
    pentagon? = ∀? λ _ → ∀? λ _ → ∀? λ _ → ∀? λ _ → ∀? λ _ → ∀? λ _ → ∀? λ _ → ∀? λ _ → ∀? λ _ → _ ≟ _

    hexagon? : Dec Hexagon
    hexagon? = ∀? λ _ → ∀? λ _ → ∀? λ _ → ∀? λ _ → ∀? λ _ → ∀? λ _ → _ ≟ _

    hexagon⁻¹? : Dec Hexagon⁻¹
    hexagon⁻¹? = ∀? λ _ → ∀? λ _ → ∀? λ _ → ∀? λ _ → ∀? λ _ → ∀? λ _ → _ ≟ _

    inverses? : Dec Inverses
    inverses? = ∀? λ _ → ∀? λ _ → ∀? λ _ → _ ≟ _

  -- The same data as matrices on the qubit with total charge τ.  R' holds the
  -- phases R^{τf}_τ, for f = 1, τ.
  open Matrices K

  Fm Rm Rm⁻¹ R'm : Matrix
  Fm = (F₁₁ , F₁τ) , (Fτ₁ , Fττ)
  Rm = (R₁ , 0r) , (0r , Rτ)
  Rm⁻¹ = (R₁⁻¹ , 0r) , (0r , Rτ⁻¹)
  R'm = (1r , 0r) , (0r , Rτ)

-- ---------------------------------------------------------------------------
-- The braid relation follows from F² = 1 and the hexagon
-- ---------------------------------------------------------------------------

module FromHexagon (K : CommRing ℓ-zero) where
  open CommRingStr (snd K)
  open Matrices K

  scalar : ⟨ K ⟩ → Matrix
  scalar c = (c , 0r) , (0r , c)

  private
    left₁ : ∀ a c → 1r · a + 0r · c ≡ a
    left₁ a c = solve! K

    left₂ : ∀ a c → 0r · a + 1r · c ≡ c
    left₂ a c = solve! K

    sc₁₁ : ∀ x a b c → x · a + 0r · c ≡ a · x + b · 0r
    sc₁₁ x a b c = solve! K

    sc₁₂ : ∀ x a b d → x · b + 0r · d ≡ a · 0r + b · x
    sc₁₂ x a b d = solve! K

    sc₂₁ : ∀ x a c d → 0r · a + x · c ≡ c · x + d · 0r
    sc₂₁ x a c d = solve! K

    sc₂₂ : ∀ x b c d → 0r · b + x · d ≡ c · 0r + d · x
    sc₂₂ x b c d = solve! K

  one-⋆ : ∀ M → one ⋆ M ≡ M
  one-⋆ ((a , b) , (c , d)) = ≡-× (≡-× (left₁ a c) (left₁ b d)) (≡-× (left₂ a c) (left₂ b d))

  scalar-commutes : ∀ x M → scalar x ⋆ M ≡ M ⋆ scalar x
  scalar-commutes x ((a , b) , (c , d)) =
    ≡-× (≡-× (sc₁₁ x a b c) (sc₁₂ x a b d)) (≡-× (sc₂₁ x a c d) (sc₂₂ x b c d))

  -- Two matrices are equal when they do the same to every row.
  matrix-ext : ∀ M N → (∀ v → v * M ≡ v * N) → M ≡ N
  matrix-ext M N h = sym (one-⋆ M) ∙ ≡-× (h (fst one)) (h (snd one)) ∙ one-⋆ N

  three : ∀ v L M N → v * (L ⋆ M ⋆ N) ≡ ((v * L) * M) * N
  three v L M N = *-⋆ v (L ⋆ M) N ∙ cong (_* N) (*-⋆ v L M)

  -- THEOREM.  If F² = 1, R F R = F R' F, and R' R commutes with F, then
  -- σ₀ = R and σ₁ = F R F satisfy  σ₀ σ₁ σ₀ = σ₁ σ₀ σ₁.
  --
  -- Read rows left to right:  R F R F R  =  F R' F F R  =  F R' R,  and
  -- F R F R F R F  =  F F R' F F R F  =  R' R F  =  F R' R.
  braid : (F R R' : Matrix)
    → F ⋆ F ≡ one
    → R ⋆ F ⋆ R ≡ F ⋆ R' ⋆ F
    → R' ⋆ R ⋆ F ≡ F ⋆ (R' ⋆ R)
    → R ⋆ (F ⋆ R ⋆ F) ⋆ R ≡ F ⋆ R ⋆ F ⋆ R ⋆ (F ⋆ R ⋆ F)
  braid F R R' FF hex comm = matrix-ext _ _ λ v →
      three v R (F ⋆ R ⋆ F) R
    ∙ cong (_* R) (three (v * R) F R F)
    ∙ cong (λ x → (x * F) * R) (hex' v)
    ∙ cong (_* R) (ff ((v * F) * R'))
    ∙ sym (three v F R' R)
    ∙ cong (v *_) (sym (comm-rows))
    ∙ sym (rhs v)
    where
    hex' : ∀ v → ((v * R) * F) * R ≡ ((v * F) * R') * F
    hex' v = sym (three v R F R) ∙ cong (v *_) hex ∙ three v F R' F

    ff : ∀ v → (v * F) * F ≡ v
    ff v = sym (*-⋆ v F F) ∙ cong (v *_) FF ∙ *-one v

    comm-rows : R' ⋆ R ⋆ F ≡ F ⋆ R' ⋆ R
    comm-rows = comm ∙ ⋆-assoc
      where
      ⋆-assoc : F ⋆ (R' ⋆ R) ≡ F ⋆ R' ⋆ R
      ⋆-assoc = ≡-× (*-⋆ (fst F) R' R) (*-⋆ (snd F) R' R)

    -- F R F R F R F  =  R' R F
    rhs : ∀ v → v * (F ⋆ R ⋆ F ⋆ R ⋆ (F ⋆ R ⋆ F)) ≡ v * (R' ⋆ R ⋆ F)
    rhs v =
        three v (F ⋆ R ⋆ F) R (F ⋆ R ⋆ F)
      ∙ cong (λ x → (x * R) * (F ⋆ R ⋆ F)) (three v F R F)
      ∙ three _ F R F
      ∙ cong (λ x → ((x * F) * R) * F) (hex' (v * F))
      ∙ cong (λ x → ((x * F) * R) * F) (cong (_* F) (cong (_* R') (ff v)))
      ∙ cong (λ x → (x * R) * F) (ff (v * R'))
      ∙ sym (three v R' R F)

-- ---------------------------------------------------------------------------
-- The genuine data
-- ---------------------------------------------------------------------------

-- ℤ[φ⁻¹] is Braids.FibonacciGates.ℤτ.  Add s with s² = φ⁻¹, then ζ with
-- ζ² = φ⁻¹ ζ - 1.
module ℤτ = G.ℤτ
module ℤτs = Quadratic ℤτ.ring (pos 0 , pos 0) G.τ
module ℤτsζ = Quadratic ℤτs.ring (ℤτs.embed G.τ) (ℤτs.embed (negsuc 0 , pos 0))

module Genuine where
  open CommRingStr (snd ℤτsζ.ring)

  φ⁻¹ √φ⁻¹ ζ : ℤτsζ.Carrier
  φ⁻¹ = ℤτsζ.embed (ℤτs.embed G.τ)
  √φ⁻¹ = ℤτsζ.embed ((pos 0 , pos 0) , (pos 1 , pos 0))
  ζ = ℤτs.embed (pos 0 , pos 0) , ℤτs.embed (pos 1 , pos 0)

  -- The numbers are what they should be.
  φ⁻¹-equation : φ⁻¹ · φ⁻¹ ≡ 1r - φ⁻¹
  φ⁻¹-equation = refl

  √φ⁻¹-equation : √φ⁻¹ · √φ⁻¹ ≡ φ⁻¹
  √φ⁻¹-equation = refl

  ζ⁵≡1 : ζ · ζ · ζ · ζ · ζ ≡ 1r
  ζ⁵≡1 = refl

  -- ζ + ζ̄ = 2 cos(2π/5) = φ⁻¹, so ζ is e^(2πi/5) or its conjugate.
  ζ-real-part : ζ + ℤτsζ.conj ζ ≡ φ⁻¹
  ζ-real-part = refl

  open FibonacciData ℤτsζ.ring
    φ⁻¹ √φ⁻¹ √φ⁻¹ (- φ⁻¹)
    (ζ · ζ · ζ) (- (ζ · ζ · ζ · ζ)) (ζ · ζ) (- ζ) public

  _≟_ : Discrete ℤτsζ.Carrier
  _≟_ = pairs (pairs (pairs discreteℤ))

  open Decide _≟_

-- THEOREM.  The genuine Fibonacci data satisfies the pentagon and both hexagons.
genuine-pentagon : Genuine.Pentagon
genuine-pentagon = decide (Genuine.Decide.pentagon? Genuine._≟_) refl

genuine-hexagon : Genuine.Hexagon
genuine-hexagon = decide (Genuine.Decide.hexagon? Genuine._≟_) refl

genuine-hexagon⁻¹ : Genuine.Hexagon⁻¹
genuine-hexagon⁻¹ = decide (Genuine.Decide.hexagon⁻¹? Genuine._≟_) refl

genuine-inverses : Genuine.Inverses
genuine-inverses = decide (Genuine.Decide.inverses? Genuine._≟_) refl

-- ---------------------------------------------------------------------------
-- The data of Braids.FibonacciGates
-- ---------------------------------------------------------------------------

module Rescaled where
  open CommRingStr (snd G.ℤζ.ring)

  open FibonacciData G.ℤζ.ring
    G.τ' 1r G.τ' (- G.τ')
    (G.ζ · G.ζ · G.ζ) (- (G.ζ · G.ζ · G.ζ · G.ζ)) (G.ζ · G.ζ) (- G.ζ) public

  _≟_ : Discrete G.ℤζ.Carrier
  _≟_ = pairs (pairs discreteℤ)

  -- These are the matrices of Braids.FibonacciGates.
  same-F : Fm ≡ G.F
  same-F = refl

  same-R : Rm ≡ G.R
  same-R = refl

  same-R⁻¹ : Rm⁻¹ ≡ G.R⁻¹
  same-R⁻¹ = refl

-- THEOREM.  The data of Braids.FibonacciGates satisfies the pentagon and both
-- hexagons.
rescaled-pentagon : Rescaled.Pentagon
rescaled-pentagon = decide (Rescaled.Decide.pentagon? Rescaled._≟_) refl

rescaled-hexagon : Rescaled.Hexagon
rescaled-hexagon = decide (Rescaled.Decide.hexagon? Rescaled._≟_) refl

rescaled-hexagon⁻¹ : Rescaled.Hexagon⁻¹
rescaled-hexagon⁻¹ = decide (Rescaled.Decide.hexagon⁻¹? Rescaled._≟_) refl

rescaled-inverses : Rescaled.Inverses
rescaled-inverses = decide (Rescaled.Decide.inverses? Rescaled._≟_) refl

-- ---------------------------------------------------------------------------
-- The two are related by a gauge transformation
-- ---------------------------------------------------------------------------

-- Numbers of ℤ[φ⁻¹, ζ] are numbers of ℤ[φ⁻¹, √φ⁻¹, ζ].
ι : G.ℤζ.Carrier → ℤτsζ.Carrier
ι (x , y) = ℤτs.embed x , ℤτs.embed y

module Gauge where
  open CommRingStr (snd ℤτsζ.ring)
  open Genuine using (φ⁻¹ ; √φ⁻¹ ; _≟_)

  -- Rescale each fusion vertex a × b → c by  u a b c.  Only the vertex
  -- τ × τ → 1 changes, by 1/√φ⁻¹ = √φ⁻¹ (1 + φ⁻¹).
  u : Label → Label → Label → ℤτsζ.Carrier
  u τ τ 𝟏 = √φ⁻¹ · (1r + φ⁻¹)
  u _ _ _ = 1r

  u-invertible : √φ⁻¹ · u τ τ 𝟏 ≡ 1r
  u-invertible = refl

  -- The gauge transformation, with the denominators cleared:
  --
  --   F'^{abc}_{d;ef}  =  u^{ab}_e u^{ec}_d / (u^{bc}_f u^{af}_d)  F^{abc}_{d;ef}
  --   R'^{ab}_c        =  u^{ba}_c / u^{ab}_c  R^{ab}_c
  Gauge-F Gauge-R : Type
  Gauge-F = ∀ a b c d e f
    → ι (Rescaled.F a b c d e f) · u b c f · u a f d ≡ u a b e · u e c d · Genuine.F a b c d e f
  Gauge-R = ∀ a b c → ι (Rescaled.R a b c) · u a b c ≡ u b a c · Genuine.R a b c

  gauge-F? : Dec Gauge-F
  gauge-F? = ∀? λ _ → ∀? λ _ → ∀? λ _ → ∀? λ _ → ∀? λ _ → ∀? λ _ → _ ≟ _

  gauge-R? : Dec Gauge-R
  gauge-R? = ∀? λ _ → ∀? λ _ → ∀? λ _ → _ ≟ _

-- THEOREM.  The data of Braids.FibonacciGates is the genuine data after the gauge
-- transformation u.
gauge-F : Gauge.Gauge-F
gauge-F = decide Gauge.gauge-F? refl

gauge-R : Gauge.Gauge-R
gauge-R = decide Gauge.gauge-R? refl

-- ---------------------------------------------------------------------------
-- The qubit: F² = 1, F and R are unitary, and the braid relation
-- ---------------------------------------------------------------------------

module GenuineQubit where
  open CommRingStr (snd ℤτsζ.ring)
  open Matrices ℤτsζ.ring
  open Genuine using (Fm ; Rm ; Rm⁻¹ ; R'm ; φ⁻¹ ; √φ⁻¹)
  open FromHexagon ℤτsζ.ring

  -- THEOREM.  F² = 1.  Each entry is one of the pentagon equations.
  F²≡one : Fm ⋆ Fm ≡ one
  F²≡one = ≡-×
    (≡-× (sym (genuine-pentagon τ τ τ τ 𝟏 𝟏 τ τ 𝟏)) (sym (genuine-pentagon τ τ τ τ 𝟏 𝟏 τ τ τ)))
    (≡-× (sym (genuine-pentagon τ τ τ τ 𝟏 τ τ τ 𝟏)) (sym (genuine-pentagon τ τ τ τ 𝟏 τ τ τ τ)))

  -- R F R = F R' F.  Each entry is one of the hexagon equations.
  hexagon-matrix : Rm ⋆ Fm ⋆ Rm ≡ Fm ⋆ R'm ⋆ Fm
  hexagon-matrix = ≡-×
    (≡-× (genuine-hexagon τ τ τ τ 𝟏 𝟏) (genuine-hexagon τ τ τ τ 𝟏 τ))
    (≡-× (genuine-hexagon τ τ τ τ τ 𝟏) (genuine-hexagon τ τ τ τ τ τ))

  -- R' R = R₁ times the identity, by the hexagon with total charge 1.
  R'R-scalar : R'm ⋆ Rm ≡ scalar (Genuine.R τ τ 𝟏)
  R'R-scalar = ≡-× (≡-× refl refl) (≡-× refl (genuine-hexagon τ τ τ 𝟏 τ τ))

  gate gate⁻¹ : Fin 2 → Matrix
  gate fzero = Rm
  gate (fsuc fzero) = Fm ⋆ Rm ⋆ Fm
  gate⁻¹ fzero = Rm⁻¹
  gate⁻¹ (fsuc fzero) = Fm ⋆ Rm⁻¹ ⋆ Fm

  -- THEOREM.  σ₀ = R and σ₁ = F R F satisfy the braid relation, by the pentagon
  -- and the hexagon.
  braid-from-hexagon : gate fzero ⋆ gate (fsuc fzero) ⋆ gate fzero
                     ≡ gate (fsuc fzero) ⋆ gate fzero ⋆ gate (fsuc fzero)
  braid-from-hexagon = braid Fm Rm R'm F²≡one hexagon-matrix
    (cong (_⋆ Fm) R'R-scalar ∙ scalar-commutes (Genuine.R τ τ 𝟏) Fm ∙ cong (Fm ⋆_) (sym R'R-scalar))

  right-inverse : ∀ i → gate i ⋆ gate⁻¹ i ≡ one
  right-inverse fzero = refl
  right-inverse (fsuc fzero) = refl

  left-inverse : ∀ i → gate⁻¹ i ⋆ gate i ≡ one
  left-inverse fzero = refl
  left-inverse (fsuc fzero) = refl

  gate-commute : ∀ i j → Far i j → gate i ⋆ gate j ≡ gate j ⋆ gate i
  gate-commute fzero fzero ()
  gate-commute fzero (fsuc fzero) ()
  gate-commute (fsuc fzero) fzero ()
  gate-commute (fsuc fzero) (fsuc fzero) ()

  gate-braid : ∀ i j → Adj i j → gate i ⋆ gate j ⋆ gate i ≡ gate j ⋆ gate i ⋆ gate j
  gate-braid fzero fzero ()
  gate-braid fzero (fsuc fzero) _ = braid-from-hexagon
  gate-braid (fsuc fzero) fzero ()
  gate-braid (fsuc fzero) (fsuc fzero) ()

  -- The usual inner product  x x̄' + y ȳ'.  The genuine F and R are unitary.
  open Totals ℤτs.ring (ℤτs.embed G.τ) (ℤτs.embed (negsuc 0 , pos 0)) (ℤτs.embed (pos 1 , pos 0)) public

  -- THEOREM.  F and R are unitary.
  F-unitary : IsUnitary Fm
  F-unitary = record { row₁ = refl ; row₂ = refl ; crossed₁ = refl ; crossed₂ = refl }

  R-unitary : IsUnitary Rm
  R-unitary = record { row₁ = refl ; row₂ = refl ; crossed₁ = refl ; crossed₂ = refl }

  gate-unitary : ∀ i → IsUnitary (gate i)
  gate-unitary fzero = R-unitary
  gate-unitary (fsuc fzero) = record { row₁ = refl ; row₂ = refl ; crossed₁ = refl ; crossed₂ = refl }

  -- THEOREM (braids-are-unitary).  Every braid on three strands acts on the
  -- genuine qubit by a unitary matrix.  Braids.Representations builds the action
  -- from the gates above.
  open UnitaryRepresentation ℤτs.ring (ℤτs.embed G.τ) (ℤτs.embed (negsuc 0 , pos 0)) (ℤτs.embed (pos 1 , pos 0))
    gate gate⁻¹ right-inverse left-inverse gate-commute gate-braid gate-unitary
    using (matrix ; braids-are-unitary ; total-preserved) public

  -- The rescaled basis: the state (x , y) of Braids.FibonacciGates is the state
  -- (x , √φ⁻¹ y) here.
  D D⁻¹ : Matrix
  D = (1r , 0r) , (0r , √φ⁻¹)
  D⁻¹ = (1r , 0r) , (0r , √φ⁻¹ · (1r + φ⁻¹))

  D-inverse : D ⋆ D⁻¹ ≡ one
  D-inverse = refl

  ιm : Matrices.Matrix G.ℤζ.ring → Matrix
  ιm ((a , b) , (c , d)) = (ι a , ι b) , (ι c , ι d)

  -- THEOREM.  The gates of Braids.FibonacciGates are the genuine gates, written in
  -- the rescaled basis.
  rescaled-F : ιm G.F ≡ D ⋆ Fm ⋆ D⁻¹
  rescaled-F = refl

  rescaled-gates : ∀ i → ιm (G.gate i) ≡ D ⋆ gate i ⋆ D⁻¹
  rescaled-gates fzero = refl
  rescaled-gates (fsuc fzero) = refl


-- ---------------------------------------------------------------------------
-- The same for the gates of Braids.FibonacciGates
-- ---------------------------------------------------------------------------

module RescaledQubit where
  open CommRingStr (snd G.ℤζ.ring)
  open Matrices G.ℤζ.ring
  open Rescaled using (Fm ; Rm ; R'm)
  open FromHexagon G.ℤζ.ring

  -- THEOREM.  F² = 1, by the pentagon.
  F²≡one : G.F ⋆ G.F ≡ one
  F²≡one = ≡-×
    (≡-× (sym (rescaled-pentagon τ τ τ τ 𝟏 𝟏 τ τ 𝟏)) (sym (rescaled-pentagon τ τ τ τ 𝟏 𝟏 τ τ τ)))
    (≡-× (sym (rescaled-pentagon τ τ τ τ 𝟏 τ τ τ 𝟏)) (sym (rescaled-pentagon τ τ τ τ 𝟏 τ τ τ τ)))

  hexagon-matrix : Rm ⋆ Fm ⋆ Rm ≡ Fm ⋆ R'm ⋆ Fm
  hexagon-matrix = ≡-×
    (≡-× (rescaled-hexagon τ τ τ τ 𝟏 𝟏) (rescaled-hexagon τ τ τ τ 𝟏 τ))
    (≡-× (rescaled-hexagon τ τ τ τ τ 𝟏) (rescaled-hexagon τ τ τ τ τ τ))

  R'R-scalar : R'm ⋆ Rm ≡ scalar (Rescaled.R τ τ 𝟏)
  R'R-scalar = ≡-× (≡-× refl refl) (≡-× refl (rescaled-hexagon τ τ τ 𝟏 τ τ))

  -- THEOREM.  The braid relation for the gates of Braids.FibonacciGates, from
  -- the pentagon and the hexagon.  Braids.FibonacciGates.gate-braid checks the
  -- same equation by computing both sides; the two proofs are equal, because
  -- matrices form a set.
  braid-from-hexagon : G.gate fzero ⋆ G.gate (fsuc fzero) ⋆ G.gate fzero
                     ≡ G.gate (fsuc fzero) ⋆ G.gate fzero ⋆ G.gate (fsuc fzero)
  braid-from-hexagon = braid Fm Rm R'm F²≡one hexagon-matrix
    (cong (_⋆ Fm) R'R-scalar ∙ scalar-commutes (Rescaled.R τ τ 𝟏) Fm ∙ cong (Fm ⋆_) (sym R'R-scalar))

  same-as-gate-braid : braid-from-hexagon ≡ G.gate-braid fzero (fsuc fzero) tt
  same-as-gate-braid = isSetMatrix _ _ _ _
    where
    isSetMatrix : isSet Matrix
    isSetMatrix = isSet× (isSet× is-set is-set) (isSet× is-set is-set)

  -- THEOREM.  F and R are unitary for the total probability |x|² + φ⁻¹ |y|².
  F-unitary : G.IsUnitary G.F
  F-unitary = record { row₁ = refl ; row₂ = refl ; crossed₁ = refl ; crossed₂ = refl }

  R-unitary : G.IsUnitary G.R
  R-unitary = G.gate-unitary fzero

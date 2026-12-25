{-
The braids of one Fibonacci qubit come as close as you like to every gate, up to a
global phase.  This file proves the two algebraic facts behind that statement; the
last step is a classical theorem about SU(2), cited below.

THE GROUP.  On the genuine unitary qubit of Braids.FibonacciPentagonHexagon,
det σ₀ = det σ₁ = -ζ².  With a phase μ such that μ² = -ζ³ the gates μσ₀ and μσ₁
have determinant (-ζ³)(-ζ²) = ζ⁵ = 1, so they lie in SU(2).  Let Γ be the group
they generate, and Γ̄ its closure in SU(2).  Every element of Γ is a braid gate
times a power of μ, so a gate up to phase that Γ̄ contains is one that braids
approximate.  μ is not in ℤ[ζ], but its square is, so the squares (μσᵢ)² = -ζ³σᵢ²
are exact matrices here.

FACT 1, Γ IS INFINITE (Braids.FibonacciInfinitelyManyGates).  σ₀σ₁⁻¹ = (μσ₀)(μσ₁)⁻¹
is in Γ, and its powers are pairwise different, even up to a scalar.

FACT 2, Γ LIES IN NO N(T) (this file).  For a maximal torus T of SU(2), a circle
of rotations about one axis, its normalizer N(T) contains T with index 2.  So the
square of every element of N(T) lies in T, and any two such squares commute.  Here
g = μσ₀ and h = μσ₁ have

    g² h²  ≠  h² g²        and        g² h²  ≠  - h² g²,

so g and h do not both lie in any N(T).  (The second inequality says the same for
the images in SO(3) = SU(2)/±1.)

CITED, NOT PROVED: every closed subgroup of SU(2) is finite, or lies in the
normalizer N(T) of some maximal torus T, or is SU(2) itself.  (A closed subgroup
is a Lie group.  If it is infinite and not SU(2), its identity component is a
circle T, and the group normalizes T.)  See Bröcker and tom Dieck,
"Representations of Compact Lie Groups" (Springer, 1985), or the discussion in
Freedman, Larsen and Wang, "The two-eigenvalue problem and density of Jones
representation of braid groups", Comm. Math. Phys. 228 (2002), 177–199.

THE DEDUCTION.  Γ̄ is a closed subgroup of SU(2).  It is infinite by Fact 1, and
it lies in no N(T) by Fact 2, since g, h ∈ Γ̄.  By the cited theorem Γ̄ = SU(2).
So for every gate U ∈ U(2) and every ε > 0 there is a braid b and a phase c with
|matrix b - c U| < ε: braids of one Fibonacci qubit approximate every gate up to
a global phase.  This is the case of three strands of the theorem of Freedman,
Larsen and Wang.  The repository has no real numbers, so the cited theorem and the
deduction are on paper; Facts 1 and 2 are proved here, by exact computation.

THE BASIS.  The facts are proved for the genuine unitary gates (Genuine), and also
for the gates of Braids.FibonacciGates (Rescaled), which are the same gates in a
rescaled basis: G = D g D⁻¹ (FibonacciPentagonHexagon.rescaled-gates).
Conjugation by D keeps products, determinants and traces, so it keeps both facts.

MAIN RESULTS.

    Genuine.g²-in-SU2, h²-in-SU2    (μσ₀)² and (μσ₁)² are unitary of determinant 1
    Genuine.squares-do-not-commute      g² h² ≠ h² g²
    Genuine.squares-do-not-anticommute  g² h² ≠ - h² g²
    Rescaled.…                          the same for Braids.FibonacciGates
-}
module Braids.FibonacciDensity where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Structure
open import Cubical.Data.Bool using (Dec→Bool ; true≢false ; false)
open import Cubical.Data.Sigma
open import Cubical.Data.SumFin using (fzero ; fsuc)
open import Cubical.Algebra.CommRing
open import Cubical.Relation.Nullary using (¬_ ; Dec ; yes ; no ; Discrete)

open import Braids.Matrices
import Braids.FibonacciGates as G
import Braids.FibonacciPentagonHexagon as PH
open import Braids.FibonacciInfinitelyManyGates using (module MatrixAlgebra)

-- When the test computes to false, Agda accepts refl as the last argument.
apart : {A : Type} (d : Dec A) → Dec→Bool d ≡ false → ¬ A
apart (yes a) p _ = true≢false p
apart (no ¬a) _ = ¬a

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
-- The genuine unitary gates
-- ---------------------------------------------------------------------------

module Genuine where
  private
    module Q = PH.GenuineQubit
    module K = PH.ℤτsζ
  open CommRingStr (snd K.ring)
  open Matrices K.ring
  open MatrixAlgebra K.ring
  open PH.Genuine using (ζ)

  sameMatrix? : Discrete Matrix
  sameMatrix? = pairs (pairs PH.Genuine._≟_)

  det-gate : ∀ i → det (Q.gate i) ≡ - (ζ · ζ)
  det-gate fzero = refl
  det-gate (fsuc fzero) = refl

  -- μ² for the phase μ that makes the determinants 1.
  μ² : K.Carrier
  μ² = - (ζ · ζ · ζ)

  μ²-det : μ² · (- (ζ · ζ)) ≡ 1r
  μ²-det = refl

  -- (μσ₀)² and (μσ₁)².
  g² h² : Matrix
  g² = μ² ·ₘ (Q.gate fzero ⋆ Q.gate fzero)
  h² = μ² ·ₘ (Q.gate (fsuc fzero) ⋆ Q.gate (fsuc fzero))

  -- THEOREM.  Both are in SU(2): unitary, with determinant 1.
  g²-in-SU2 : Q.IsUnitary g² × (det g² ≡ 1r)
  g²-in-SU2 = record { row₁ = refl ; row₂ = refl ; crossed₁ = refl ; crossed₂ = refl } , refl

  h²-in-SU2 : Q.IsUnitary h² × (det h² ≡ 1r)
  h²-in-SU2 = record { row₁ = refl ; row₂ = refl ; crossed₁ = refl ; crossed₂ = refl } , refl

  -- THEOREM.  The squares do not commute, so μσ₀ and μσ₁ lie in no normalizer of
  -- a maximal torus.
  squares-do-not-commute : ¬ (g² ⋆ h² ≡ h² ⋆ g²)
  squares-do-not-commute = apart (sameMatrix? (g² ⋆ h²) (h² ⋆ g²)) refl

  -- THEOREM.  Nor up to sign, so the same holds in SO(3).
  squares-do-not-anticommute : ¬ (g² ⋆ h² ≡ (- 1r) ·ₘ (h² ⋆ g²))
  squares-do-not-anticommute = apart (sameMatrix? (g² ⋆ h²) ((- 1r) ·ₘ (h² ⋆ g²))) refl

  -- σ₀σ₁⁻¹, whose powers are all different (Fact 1), is in SU(2) as it stands.
  σ₀σ₁⁻¹-in-SU2 : Q.IsUnitary (Q.gate fzero ⋆ Q.gate⁻¹ (fsuc fzero))
                × (det (Q.gate fzero ⋆ Q.gate⁻¹ (fsuc fzero)) ≡ 1r)
  σ₀σ₁⁻¹-in-SU2 = record { row₁ = refl ; row₂ = refl ; crossed₁ = refl ; crossed₂ = refl } , refl

-- ---------------------------------------------------------------------------
-- The same in the basis of Braids.FibonacciGates
-- ---------------------------------------------------------------------------

module Rescaled where
  open CommRingStr (snd G.ℤζ.ring)
  open Matrices G.ℤζ.ring
  open MatrixAlgebra G.ℤζ.ring
  open G using (ζ ; sameMatrix?)

  μ² : G.Amplitude
  μ² = - (ζ · ζ · ζ)

  g² h² : Matrix
  g² = μ² ·ₘ (G.gate fzero ⋆ G.gate fzero)
  h² = μ² ·ₘ (G.gate (fsuc fzero) ⋆ G.gate (fsuc fzero))

  -- Unitary for the total probability |x|² + τ |y|², with determinant 1.
  g²-in-SU2 : G.IsUnitary g² × (det g² ≡ 1r)
  g²-in-SU2 = record { row₁ = refl ; row₂ = refl ; crossed₁ = refl ; crossed₂ = refl } , refl

  h²-in-SU2 : G.IsUnitary h² × (det h² ≡ 1r)
  h²-in-SU2 = record { row₁ = refl ; row₂ = refl ; crossed₁ = refl ; crossed₂ = refl } , refl

  -- THEOREM.
  squares-do-not-commute : ¬ (g² ⋆ h² ≡ h² ⋆ g²)
  squares-do-not-commute = apart (sameMatrix? (g² ⋆ h²) (h² ⋆ g²)) refl

  -- THEOREM.
  squares-do-not-anticommute : ¬ (g² ⋆ h² ≡ (- 1r) ·ₘ (h² ⋆ g²))
  squares-do-not-anticommute = apart (sameMatrix? (g² ⋆ h²) ((- 1r) ·ₘ (h² ⋆ g²))) refl

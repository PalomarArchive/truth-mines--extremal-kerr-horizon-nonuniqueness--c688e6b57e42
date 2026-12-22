module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Shared Challenge Definitions for 4D Extremal Kerr Horizon Local Non-Uniqueness

Byte-identical definition prefix of `Challenge.lean`, imported by `Solution.lean` so that all
definitions referenced in
`ExtremalKerrHorizonNonuniqueness.extremal_kerr_horizon_local_vacuum_nonuniqueness` match
`Challenge.lean` identically for Palomar Comparator verification.
-/

@[expose] public section

noncomputable section

open Finset Matrix Set
open scoped ContDiff

namespace ExtremalKerrHorizonNonuniqueness

/-! ### 1. Four-Dimensional Lorentzian Einstein Vacuum Geometry and Killing Horizons -/

/-- Four-dimensional spacetime coordinate space `ℝ⁴`. -/
abbrev Vec4 : Type := EuclideanSpace ℝ (Fin 4)

/-- Standard `μ`-th coordinate basis vector `e_μ` in `ℝ⁴`. -/
def basisVec4 (μ : Fin 4) : Vec4 :=
  EuclideanSpace.single μ (1 : ℝ)

/-- Explicit constructor `(x₀, x₁, x₂, x₃) ∈ ℝ⁴`. -/
def mkVec4 (x₀ x₁ x₂ x₃ : ℝ) : Vec4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![x₀, x₁, x₂, x₃]

/-- `μ`-th coordinate partial derivative `∂_μ f (x)` on `ℝ⁴`. -/
def pderiv4 (μ : Fin 4) (f : Vec4 → ℝ) (x : Vec4) : ℝ :=
  fderiv ℝ f x (basisVec4 μ)

/-- Covariant `(0, 2)` tensor field on `ℝ⁴` represented by its `4 × 4` matrix components. -/
abbrev Sym2Field4 : Type := Vec4 → Matrix (Fin 4) (Fin 4) ℝ

/-- Vector field on `ℝ⁴`. -/
abbrev VecField4 : Type := Vec4 → Vec4

/-- Bilinear form `u^μ M_{μν} v^ν` associated to a `4 × 4` matrix `M` on `ℝ⁴`. -/
def bilinForm4 (M : Matrix (Fin 4) (Fin 4) ℝ) (u v : Vec4) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, M μ ν * u μ * v ν

/-- Quadratic form `v^μ M_{μν} v^ν` associated to a `4 × 4` matrix `M` on `ℝ⁴`. -/
def quadForm4 (M : Matrix (Fin 4) (Fin 4) ℝ) (v : Vec4) : ℝ :=
  bilinForm4 M v v

/-- Pointwise 4D Lorentzian signature `(-, +, +, +)` condition on a `4 × 4` real matrix. -/
structure IsLorentzianMatrix4 (M : Matrix (Fin 4) (Fin 4) ℝ) : Prop where
  isSymm : M.IsSymm
  det_neg : M.det < 0
  timelike_exists : ∃ t : Vec4, quadForm4 M t < 0
  spacelike3_exists : ∃ e₁ e₂ e₃ : Vec4,
    ∀ c₁ c₂ c₃ : ℝ, (c₁ ≠ 0 ∨ c₂ ≠ 0 ∨ c₃ ≠ 0) →
      0 < quadForm4 M (c₁ • e₁ + c₂ • e₂ + c₃ • e₃)

/-- Pointwise 4D Lorentzian metric of signature `(-, +, +, +)` on `Ω ⊆ ℝ⁴`. -/
def IsLorentzianMetric4 (g : Sym2Field4) (Ω : Set Vec4) : Prop :=
  ∀ x ∈ Ω, IsLorentzianMatrix4 (g x)

/-- Levi-Civita Christoffel symbols `Γ^σ_{μν}(x)` of a 4D metric `g`. -/
def christoffel4 (g : Sym2Field4) (x : Vec4) (σ μ ν : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * ∑ ρ : Fin 4, (g x)⁻¹ σ ρ *
    (pderiv4 μ (fun z => g z ν ρ) x +
     pderiv4 ν (fun z => g z μ ρ) x -
     pderiv4 ρ (fun z => g z μ ν) x)

/-- Riemann curvature tensor `R^σ_{ρμν}(x)` of a 4D metric `g`. -/
def riemann4 (g : Sym2Field4) (x : Vec4) (σ ρ μ ν : Fin 4) : ℝ :=
  pderiv4 μ (fun z => christoffel4 g z σ ν ρ) x -
  pderiv4 ν (fun z => christoffel4 g z σ μ ρ) x +
  ∑ lam : Fin 4,
    (christoffel4 g x σ μ lam * christoffel4 g x lam ν ρ -
     christoffel4 g x σ ν lam * christoffel4 g x lam μ ρ)

/-- Ricci curvature tensor `Ric_{μν}(x) = R^σ_{μσν}(x)` of a 4D metric `g`. -/
def ricci4 (g : Sym2Field4) (x : Vec4) (μ ν : Fin 4) : ℝ :=
  ∑ σ : Fin 4, riemann4 g x σ μ σ ν

/-- `4 × 4` Jacobian matrix `J_{m, a}(x) = ∂_a Φ^m(x)` of a map `Φ : ℝ⁴ → ℝ⁴`. -/
def jacobianMat4 (Φ : Vec4 → Vec4) (x : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun m a => pderiv4 a (fun z => Φ z m) x

/-- Covariant `(0, 2)` tensor pullback `(Φ^* T)(x) = J(x)ᵀ T(Φ(x)) J(x)`. -/
def pullbackSym2_4 (Φ : Vec4 → Vec4) (T : Sym2Field4) : Sym2Field4 :=
  fun x => (jacobianMat4 Φ x).transpose * T (Φ x) * jacobianMat4 Φ x

/-- Exact `C^∞` 4D pure-vacuum (`Λ = 0`) Einstein equations `Ric(g) = 0` on an open `Ω ⊆ ℝ⁴`. -/
structure SatisfiesEinsteinVacuum4 (g : Sym2Field4) (Ω : Set Vec4) : Prop where
  isOpen_domain : IsOpen Ω
  smooth : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) Ω
  lorentzian : IsLorentzianMetric4 g Ω
  ricci_zero : ∀ x ∈ Ω, ∀ μ ν : Fin 4, ricci4 g x μ ν = 0

/-- Lie derivative `(ℒ_K g)_{μν}(x) = K^σ ∂_σ g_{μν} + g_{σν} ∂_μ K^σ + g_{μσ} ∂_ν K^σ`. -/
def lieDerivMetric4 (K : VecField4) (g : Sym2Field4) (x : Vec4) (μ ν : Fin 4) : ℝ :=
  (∑ σ : Fin 4, K x σ * pderiv4 σ (fun z => g z μ ν) x) +
  (∑ σ : Fin 4, g x σ ν * pderiv4 μ (fun z => K z σ) x) +
  (∑ σ : Fin 4, g x μ σ * pderiv4 ν (fun z => K z σ) x)

/-- `K` is a Killing vector field of `g` on `Ω` (`ℒ_K g = 0`). -/
def IsKillingField4 (K : VecField4) (g : Sym2Field4) (Ω : Set Vec4) : Prop :=
  ∀ x ∈ Ω, ∀ μ ν : Fin 4, lieDerivMetric4 K g x μ ν = 0

/-- Coordinate Killing vector field `∂_v = e₀` in adapted horizon coordinates `(v, r, X, Y)`. -/
def horizonGeneratorVec4 : VecField4 :=
  fun _ => basisVec4 0

/-- Scalar norm function `N_K(x) = g_x(K(x), K(x))` of a vector field `K`. -/
def killingNorm4 (K : VecField4) (g : Sym2Field4) (x : Vec4) : ℝ :=
  quadForm4 (g x) (K x)

/-- Lorentzian squared gradient norm `|∇f|_g²(x) = g^{μν}(x) ∂_μ f(x) ∂_ν f(x)`. -/
def gradNormSq4 (g : Sym2Field4) (f : Vec4 → ℝ) (x : Vec4) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, (g x)⁻¹ μ ν * pderiv4 μ f x * pderiv4 ν f x

/-- Smooth embedded degenerate (extremal, `κ = 0`) Killing horizon `H ⊆ Ω` of `(g, K)`. -/
structure IsDegenerateKillingHorizon4
    (g : Sym2Field4) (K : VecField4) (Ω H : Set Vec4) : Prop where
  subset_domain : H ⊆ Ω
  nonempty_horizon : H.Nonempty
  embedded_null_hypersurface :
    ∃ f : Vec4 → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) f Ω ∧
      H = {x ∈ Ω | f x = 0} ∧
      (∀ x ∈ H, ∃ μ : Fin 4, pderiv4 μ f x ≠ 0) ∧
      (∀ x ∈ H, gradNormSq4 g f x = 0) ∧
      (∀ x ∈ H, ∃ α : ℝ, α ≠ 0 ∧
        ∀ ν : Fin 4, (∑ μ : Fin 4, g x μ ν * K x μ) = α * pderiv4 ν f x)
  killing : IsKillingField4 K g Ω
  generator_nonvanishing : ∀ x ∈ H, K x ≠ 0
  null_on_horizon : ∀ x ∈ H, killingNorm4 K g x = 0
  zero_surface_gravity : ∀ x ∈ H, ∀ μ : Fin 4, pderiv4 μ (killingNorm4 K g) x = 0

/-- Unmarked local `C^k` diffeomorphism-isometry `ψ : (U₁, g₁) → (U₂, g₂)` (`ψ* g₂ = g₁` with
nonvanishing Jacobian determinant on `U₁`, with no Killing-field, horizon, or orientation assumption). -/
structure IsLocalIsometry4
    (k : ℕ∞) (g₁ g₂ : Sym2Field4) (U₁ U₂ : Set Vec4) (ψ : Vec4 → Vec4) : Prop where
  isOpen_src : IsOpen U₁
  isOpen_dst : IsOpen U₂
  contDiff : ContDiffOn ℝ k ψ U₁
  mapsTo : MapsTo ψ U₁ U₂
  jacobian_det_ne_zero : ∀ x ∈ U₁, (jacobianMat4 ψ x).det ≠ 0
  pullback_metric : ∀ x ∈ U₁, pullbackSym2_4 ψ g₂ x = g₁ x

/-! ### 2. Stereographic `S²` Charts and Textbook Extremal Kerr Metrics (`M = a = a₀`) -/

/-- Sign `ε = ±1` for North (`true ↦ +1`) and South (`false ↦ -1`) stereographic charts on `S²`. -/
def poleSign (isNorth : Bool) : ℝ :=
  if isNorth then 1 else -1

/-- Stereographic cosine-colatitude `y_±(X, Y) = ±(1 - (X² + Y²)) / (1 + X² + Y²)`. -/
def stereoY (isNorth : Bool) (X Y : ℝ) : ℝ :=
  poleSign isNorth * (1 - (X ^ 2 + Y ^ 2)) / (1 + (X ^ 2 + Y ^ 2))

/-- 4D stereographic transition `(v, r, X, Y) ↦ (v, r, X / (X² + Y²), Y / (X² + Y²))`. -/
def stereoTransition4 (z : Vec4) : Vec4 :=
  let ρ2 := (z 2) ^ 2 + (z 3) ^ 2
  mkVec4 (z 0) (z 1) (z 2 / ρ2) (z 3 / ρ2)

/-- Local stereographic-to-cylindrical map `(v, r, X, Y) ↦ (v, r, y_±(X, Y), arctan(Y / X))`. -/
def stereoToCylX4 (isNorth : Bool) (z : Vec4) : Vec4 :=
  mkVec4 (z 0) (z 1) (stereoY isNorth (z 2) (z 3)) (Real.arctan (z 3 / z 2))

/-- Complementary local stereographic-to-cylindrical map `(v, r, X, Y) ↦ (v, r, y_±(X, Y), -arctan(X / Y))`. -/
def stereoToCylY4 (isNorth : Bool) (z : Vec4) : Vec4 :=
  mkVec4 (z 0) (z 1) (stereoY isNorth (z 2) (z 3)) (-Real.arctan (z 2 / z 3))

/-- Textbook ingoing Eddington–Finkelstein extremal Kerr metric (`M = a = a₀`) in `(v_EF, R, y, φ_EF)`. -/
def standardIngoingEFExtremalKerrMetric4 (a₀ : ℝ) (z : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let R := z 1
  let y := z 2
  let Sig := R ^ 2 + a₀ ^ 2 * y ^ 2
  let Del := (R - a₀) ^ 2
  let g00 := -(1 - 2 * a₀ * R / Sig)
  let g03 := -2 * a₀ ^ 2 * R * (1 - y ^ 2) / Sig
  let g13 := -a₀ * (1 - y ^ 2)
  let g22 := Sig / (1 - y ^ 2)
  let g33 := (1 - y ^ 2) * ((R ^ 2 + a₀ ^ 2) ^ 2 - Del * a₀ ^ 2 * (1 - y ^ 2)) / Sig
  !![g00, 1,   0,   g03;
     1,   0,   0,   g13;
     0,   0,   g22, 0;
     g03, g13, 0,   g33]

/-- Global affine diffeomorphism `(v, r, y, φ) ↦ (2 a₀² v, a₀ + r, y, φ + a₀ v)` from
horizon-adapted coordinates onto standard ingoing Eddington–Finkelstein extremal Kerr coordinates. -/
def efExtremalKerrCoordMap4 (a₀ : ℝ) (x : Vec4) : Vec4 :=
  mkVec4 (2 * a₀ ^ 2 * x 0) (a₀ + x 1) (x 2) (x 3 + a₀ * x 0)

/-- Exterior Boyer–Lindquist domain `Ω_BL = {(t, R, y, φ_BL) ∈ ℝ⁴ | a₀ < R ∧ |y| < 1}`. -/
def blExtremalKerrDomain4 (a₀ : ℝ) : Set Vec4 :=
  {z : Vec4 | a₀ < z 1 ∧ |z 2| < 1}

/-- Textbook Boyer–Lindquist extremal Kerr metric (`M = a = a₀`) in `(t, R, y, φ_BL)`. -/
def boyerLindquistExtremalKerrMetric4 (a₀ : ℝ) (z : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let R := z 1
  let y := z 2
  let Sig := R ^ 2 + a₀ ^ 2 * y ^ 2
  let Del := (R - a₀) ^ 2
  let g00 := -(1 - 2 * a₀ * R / Sig)
  let g03 := -2 * a₀ ^ 2 * R * (1 - y ^ 2) / Sig
  let g11 := Sig / Del
  let g22 := Sig / (1 - y ^ 2)
  let g33 := (1 - y ^ 2) * ((R ^ 2 + a₀ ^ 2) ^ 2 - Del * a₀ ^ 2 * (1 - y ^ 2)) / Sig
  !![g00, 0,   0,   g03;
     0,   g11, 0,   0;
     0,   0,   g22, 0;
     g03, 0,   0,   g33]

/-- Exterior tortoise diffeomorphism `(t, R, y, φ_BL) ↦ (v_EF, R, y, φ_EF)` on `R > a₀`. -/
def blToIngoingEF4 (a₀ : ℝ) (z : Vec4) : Vec4 :=
  mkVec4
    (z 0 + z 1 + 2 * a₀ * Real.log (z 1 - a₀) - 2 * a₀ ^ 2 / (z 1 - a₀))
    (z 1)
    (z 2)
    (z 3 - a₀ / (z 1 - a₀))

end ExtremalKerrHorizonNonuniqueness

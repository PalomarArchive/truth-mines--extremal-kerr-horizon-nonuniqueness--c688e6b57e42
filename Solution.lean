module

public import ExtremalKerrHorizonNonuniquenessImpl.ChallengeDefs
public import ExtremalKerrHorizonNonuniquenessImpl.BlackHoleUniqueness.Main

/-!
# Solution Bridge for 4D Extremal Kerr Horizon Local Non-Uniqueness

Bridges `ExtremalKerrHorizonNonuniquenessImpl.BlackHoleUniqueness.Main` into the standalone
challenge theorem `ExtremalKerrHorizonNonuniqueness.extremal_kerr_horizon_local_vacuum_nonuniqueness`.
-/

@[expose] public section

noncomputable section

open Finset Set
open scoped ContDiff

namespace ExtremalKerrHorizonNonuniqueness

private abbrev BHU_SatisfiesEinsteinVacuum4 :=
  ExtremalKerrHorizonNonuniquenessImpl.BlackHoleUniqueness.SatisfiesEinsteinVacuum4
private abbrev BHU_IsDegenerateKillingHorizon4 :=
  ExtremalKerrHorizonNonuniquenessImpl.BlackHoleUniqueness.IsDegenerateKillingHorizon4
private abbrev BHU_IsLocalIsometry4 :=
  ExtremalKerrHorizonNonuniquenessImpl.BlackHoleUniqueness.IsLocalIsometry4

private lemma satisfiesEinsteinVacuum4_of_impl {g : Sym2Field4} {Ω Ω' : Set Vec4}
    (hΩ' : IsOpen Ω') (hsub : Ω' ⊆ Ω) (h : BHU_SatisfiesEinsteinVacuum4 g Ω) :
    SatisfiesEinsteinVacuum4 g Ω' where
  isOpen_domain := hΩ'
  smooth := fun μ ν => (h.smooth μ ν).mono hsub
  lorentzian := fun x hx =>
    let hl := h.lorentzian x (hsub hx)
    ⟨hl.isSymm, hl.det_neg, hl.timelike_exists, hl.spacelike3_exists⟩
  ricci_zero := fun x hx μ ν => h.ricci_zero x (hsub hx) μ ν

private lemma isDegenerateKillingHorizon4_of_impl {g : Sym2Field4} {K : VecField4}
    {Ω Ω' H : Set Vec4} (hHsub : H ⊆ Ω') (hsub : Ω' ⊆ Ω)
    (h : BHU_IsDegenerateKillingHorizon4 g K Ω H) :
    IsDegenerateKillingHorizon4 g K Ω' H where
  subset_domain := hHsub
  nonempty_horizon := h.nonempty_horizon
  embedded_null_hypersurface := by
    rcases h.embedded_null_hypersurface with ⟨f, hcd, hHeq, hgrad, hnull, hnorm⟩
    refine ⟨f, hcd.mono hsub, ?_, hgrad, hnull, hnorm⟩
    ext x
    constructor
    · intro hx
      have hxΩ : x ∈ {y ∈ Ω | f y = 0} := hHeq ▸ hx
      exact ⟨hHsub hx, hxΩ.2⟩
    · intro ⟨hxΩ', hfx⟩
      have hxΩ : x ∈ {y ∈ Ω | f y = 0} := ⟨hsub hxΩ', hfx⟩
      exact hHeq.symm ▸ hxΩ
  killing := fun x hx μ ν => h.killing x (hsub hx) μ ν
  generator_nonvanishing := h.generator_nonvanishing
  null_on_horizon := h.null_on_horizon
  zero_surface_gravity := h.zero_surface_gravity

private lemma bhu_isLocalIsometry4_of_challenge {m : ℕ∞} {g₁ g₂ : Sym2Field4}
    {U₁ U₂ : Set Vec4} {ψ : Vec4 → Vec4}
    (h : IsLocalIsometry4 m g₁ g₂ U₁ U₂ ψ) :
    BHU_IsLocalIsometry4 m g₁ g₂ U₁ U₂ ψ where
  isOpen_src := h.isOpen_src
  isOpen_dst := h.isOpen_dst
  contDiff := h.contDiff
  mapsTo := h.mapsTo
  jacobian_det_ne_zero := h.jacobian_det_ne_zero
  pullback_metric := h.pullback_metric

/-- Embed `p : Fin d → ℝ` strictly into even multipole indices `2 (k + 2 + i)` (`> k + 2`). -/
private def evenMultipoleOf (k d : ℕ) (p : Fin d → ℝ) (n : ℕ) : ℝ :=
  ∑ i : Fin d, if n = 2 * (k + 2 + i.1) then p i else 0

private lemma evenMultipoleOf_apply_even (k d : ℕ) (p : Fin d → ℝ) (i : Fin d) :
    evenMultipoleOf k d p (2 * (k + 2 + i.1)) = p i := by
  unfold evenMultipoleOf
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hne : 2 * (k + 2 + i.1) ≠ 2 * (k + 2 + j.1) := by
      intro heq
      apply hji
      apply Fin.ext
      omega
    simp [hne]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

private lemma evenMultipoleOf_zero_low (k d : ℕ) (p : Fin d → ℝ) {m : ℕ}
    (hm : m ∈ Finset.Icc 2 (k + 2)) :
    evenMultipoleOf k d p m = 0 := by
  unfold evenMultipoleOf
  refine Finset.sum_eq_zero fun i _ => ?_
  have hm_le : m ≤ k + 2 := (Finset.mem_Icc.mp hm).2
  have hne : m ≠ 2 * (k + 2 + i.1) := by omega
  simp [hne]

private lemma evenMultipoleOf_zero_param (k d : ℕ) (m : ℕ) :
    evenMultipoleOf k d 0 m = 0 := by
  unfold evenMultipoleOf
  simp

private lemma isOpen_polarCollar (r : ℝ) : IsOpen {z : Vec4 | |z 1| < r} :=
  isOpen_lt
    (continuous_abs.comp (ExtremalKerrHorizonNonuniquenessImpl.BlackHoleUniqueness.coordCLM4 1).continuous)
    continuous_const

theorem extremal_kerr_horizon_local_vacuum_nonuniqueness
    {a₀ : ℝ} (ha₀ : 0 < a₀) (k d : ℕ) :
    ∃ (g : (Fin d → ℝ) → Bool → Sym2Field4) (r_star : (Fin d → ℝ) → ℝ),
      (∀ p : Fin d → ℝ, 0 < r_star p ∧
        (∀ b : Bool,
          SatisfiesEinsteinVacuum4 (g p b) {z : Vec4 | |z 1| < r_star p} ∧
          IsDegenerateKillingHorizon4 (g p b) horizonGeneratorVec4
            {z : Vec4 | |z 1| < r_star p} {z : Vec4 | z 1 = 0}) ∧
        (∀ z : Vec4, (z 2) ^ 2 + (z 3) ^ 2 ≠ 0 →
          pullbackSym2_4 stereoTransition4 (g p false) z = g p true z)) ∧
      ((∀ b : Bool, ∀ z : Vec4, |z 1| < r_star 0 → z 2 ≠ 0 →
          pullbackSym2_4 (stereoToCylX4 b)
            (pullbackSym2_4 (efExtremalKerrCoordMap4 a₀)
              (standardIngoingEFExtremalKerrMetric4 a₀)) z = g 0 b z) ∧
       (∀ b : Bool, ∀ z : Vec4, |z 1| < r_star 0 → z 3 ≠ 0 →
          pullbackSym2_4 (stereoToCylY4 b)
            (pullbackSym2_4 (efExtremalKerrCoordMap4 a₀)
              (standardIngoingEFExtremalKerrMetric4 a₀)) z = g 0 b z) ∧
       (∀ z ∈ blExtremalKerrDomain4 a₀,
          pullbackSym2_4 (blToIngoingEF4 a₀)
            (standardIngoingEFExtremalKerrMetric4 a₀) z =
              boyerLindquistExtremalKerrMetric4 a₀ z)) ∧
      (∀ (p : Fin d → ℝ) (b : Bool) (z : Vec4), z 1 = 0 →
        ∀ j ≤ k, ∀ μ ν : Fin 4,
          iteratedFDeriv ℝ j (fun w => g p b w μ ν) z =
            iteratedFDeriv ℝ j (fun w => g 0 b w μ ν) z) ∧
      (∀ {p₁ p₂ : Fin d → ℝ}, p₁ ≠ p₂ →
        ∀ (b₁ b₂ : Bool) {m : ℕ∞}, (2 : ℕ∞) ≤ m →
        ∀ {z₀ : Vec4}, z₀ 1 = 0 →
        ∀ {U₁ U₂ : Set Vec4}, z₀ ∈ U₁ →
          U₁ ⊆ {z : Vec4 | |z 1| < r_star p₁} →
          U₂ ⊆ {z : Vec4 | |z 1| < r_star p₂} →
        ∀ ψ : Vec4 → Vec4,
          ¬ IsLocalIsometry4 m (g p₁ b₁) (g p₂ b₂) U₁ U₂ ψ) := by
  let N : ℕ := 2 * (k + 2 + d)
  have hN : 2 ≤ N := by dsimp [N]; omega
  let q : (Fin d → ℝ) → ℕ → ℝ := fun p => evenMultipoleOf k d p
  let g : (Fin d → ℝ) → Bool → Sym2Field4 := fun p b =>
    ExtremalKerrHorizonNonuniquenessImpl.BlackHoleUniqueness.distortedExtremalKerrPolarMetric4
      b a₀ N (q p)
  have h0_collar :=
    ExtremalKerrHorizonNonuniquenessImpl.BlackHoleUniqueness.exists_polarCollar_distortedExtremalKerr
      ha₀ 2 (fun _ => 0)
  obtain ⟨r0_col, hr0_col_pos, _, hr0_cylX, hr0_cylY, _⟩ := h0_collar
  obtain ⟨r0_bs, hr0_bs_pos, hBs0_pos⟩ :=
    ExtremalKerrHorizonNonuniquenessImpl.BlackHoleUniqueness.exists_polarRadius_dekBs_pos
      ha₀ 2 (fun _ => 0)
  have hmain_p : ∀ p : Fin d → ℝ,
      ∃ r : ℝ, 0 < r ∧
        (∀ b : Bool,
          SatisfiesEinsteinVacuum4 (g p b) {z : Vec4 | |z 1| < r} ∧
          IsDegenerateKillingHorizon4 (g p b) horizonGeneratorVec4
            {z : Vec4 | |z 1| < r} {z : Vec4 | z 1 = 0} ∧
          {z : Vec4 | |z 1| < r} ⊆
            ExtremalKerrHorizonNonuniquenessImpl.BlackHoleUniqueness.distortedExtremalKerrPolarDomain4
              b a₀ N (q p)) ∧
        (∀ z : Vec4, (z 2) ^ 2 + (z 3) ^ 2 ≠ 0 →
          pullbackSym2_4 stereoTransition4 (g p false) z = g p true z) ∧
        r ≤ min r0_col r0_bs := by
    intro p
    obtain ⟨r1, hr1_pos, hvac_hor, _, _, hglue⟩ :=
      ExtremalKerrHorizonNonuniquenessImpl.BlackHoleUniqueness.exists_polarCollar_distortedExtremalKerr
        ha₀ N (q p)
    obtain ⟨r2, hr2_pos, hBs_pos⟩ :=
      ExtremalKerrHorizonNonuniquenessImpl.BlackHoleUniqueness.exists_polarRadius_dekBs_pos
        ha₀ N (q p)
    let r : ℝ := min (min r1 r2) (min r0_col r0_bs)
    have hr_pos : 0 < r :=
      lt_min (lt_min hr1_pos hr2_pos) (lt_min hr0_col_pos hr0_bs_pos)
    have hr_le_r1 : r ≤ r1 := le_trans (min_le_left _ _) (min_le_left _ _)
    have hr_le_r2 : r ≤ r2 := le_trans (min_le_left _ _) (min_le_right _ _)
    have hr_le_r0 : r ≤ min r0_col r0_bs := min_le_right _ _
    have hsub1 : {z : Vec4 | |z 1| < r} ⊆ {z : Vec4 | |z 1| < r1} := fun _ hz =>
      lt_of_lt_of_le hz hr_le_r1
    have hHsub : {z : Vec4 | z 1 = 0} ⊆ {z : Vec4 | |z 1| < r} := by
      intro z hz
      show |z 1| < r
      rw [hz, abs_zero]
      exact hr_pos
    refine ⟨r, hr_pos, fun b => ?_, hglue, hr_le_r0⟩
    refine ⟨satisfiesEinsteinVacuum4_of_impl (isOpen_polarCollar r) hsub1 (hvac_hor b).1,
            isDegenerateKillingHorizon4_of_impl hHsub hsub1 (hvac_hor b).2, ?_⟩
    intro z hz
    have hz_r2 : |z 1| < r2 := lt_of_lt_of_le hz hr_le_r2
    have hy_mem :=
      ExtremalKerrHorizonNonuniquenessImpl.BlackHoleUniqueness.stereoY_mem_Ioo_neg_two_two
        b (z 2) (z 3)
    exact hBs_pos (z 1) (abs_lt.mp hz_r2) (stereoY b (z 2) (z 3)) hy_mem
  choose r_star hr_star_spec using hmain_p
  have hg0_eq : ∀ b : Bool, g 0 b =
      ExtremalKerrHorizonNonuniquenessImpl.BlackHoleUniqueness.extremalKerrPolarMetric4 b a₀ := by
    intro b
    have h :=
      (ExtremalKerrHorizonNonuniquenessImpl.BlackHoleUniqueness.extremal_kerr_horizon_local_vacuum_nonuniqueness
        ha₀ hN (q 0)).2.1.1 (fun m _ => evenMultipoleOf_zero_param k d m) b
    exact h.1
  refine ⟨g, r_star, ?_, ?_, ?_, ?_⟩
  · intro p
    rcases hr_star_spec p with ⟨hr_pos, hcharts, hglue, _⟩
    exact ⟨hr_pos, fun b => ⟨(hcharts b).1, (hcharts b).2.1⟩, hglue⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro b z hz1 hz2
      have hr0_le := (hr_star_spec 0).2.2.2
      have hz_col : |z 1| < r0_col := lt_of_lt_of_le hz1 (le_trans hr0_le (min_le_left _ _))
      have hz_bs : |z 1| < r0_bs := lt_of_lt_of_le hz1 (le_trans hr0_le (min_le_right _ _))
      have hXY : (z 2) ^ 2 + (z 3) ^ 2 ≠ 0 :=
        ne_of_gt (lt_of_lt_of_le (sq_pos_of_ne_zero hz2) (by linarith [sq_nonneg (z 3)]))
      have hmem : stereoToCylX4 b z ∈
          ExtremalKerrHorizonNonuniquenessImpl.BlackHoleUniqueness.distortedExtremalKerrDomain4
            a₀ 2 (fun _ => 0) := by
        refine ⟨ExtremalKerrHorizonNonuniquenessImpl.BlackHoleUniqueness.abs_stereoY_lt_one_of_ne
                  hXY b, ?_⟩
        rw [← ExtremalKerrHorizonNonuniquenessImpl.BlackHoleUniqueness.dekBs_eq_distortedExtremalKerrB]
        exact hBs0_pos (z 1) (abs_lt.mp hz_bs) (stereoY b (z 2) (z 3))
          (ExtremalKerrHorizonNonuniquenessImpl.BlackHoleUniqueness.stereoY_mem_Ioo_neg_two_two
            b (z 2) (z 3))
      have hef : pullbackSym2_4 (efExtremalKerrCoordMap4 a₀)
          (standardIngoingEFExtremalKerrMetric4 a₀) (stereoToCylX4 b z) =
          ExtremalKerrHorizonNonuniquenessImpl.BlackHoleUniqueness.distortedExtremalKerrMetric4
            a₀ 2 (fun _ => 0) (stereoToCylX4 b z) :=
        ExtremalKerrHorizonNonuniquenessImpl.BlackHoleUniqueness.extremalKerrMetric4_eq_pullback_standardIngoingEF
          hmem
      have hpb : pullbackSym2_4 (stereoToCylX4 b)
          (pullbackSym2_4 (efExtremalKerrCoordMap4 a₀)
            (standardIngoingEFExtremalKerrMetric4 a₀)) z =
          pullbackSym2_4 (stereoToCylX4 b)
            (ExtremalKerrHorizonNonuniquenessImpl.BlackHoleUniqueness.distortedExtremalKerrMetric4
              a₀ 2 (fun _ => 0)) z := by
        show (jacobianMat4 (stereoToCylX4 b) z).transpose *
            (pullbackSym2_4 (efExtremalKerrCoordMap4 a₀)
              (standardIngoingEFExtremalKerrMetric4 a₀) (stereoToCylX4 b z)) *
            jacobianMat4 (stereoToCylX4 b) z = _
        rw [hef]
        rfl
      rw [hpb, hg0_eq b]
      exact hr0_cylX b z hz_col hz2
    · intro b z hz1 hz3
      have hr0_le := (hr_star_spec 0).2.2.2
      have hz_col : |z 1| < r0_col := lt_of_lt_of_le hz1 (le_trans hr0_le (min_le_left _ _))
      have hz_bs : |z 1| < r0_bs := lt_of_lt_of_le hz1 (le_trans hr0_le (min_le_right _ _))
      have hXY : (z 2) ^ 2 + (z 3) ^ 2 ≠ 0 :=
        ne_of_gt (lt_of_lt_of_le (sq_pos_of_ne_zero hz3) (by linarith [sq_nonneg (z 2)]))
      have hmem : stereoToCylY4 b z ∈
          ExtremalKerrHorizonNonuniquenessImpl.BlackHoleUniqueness.distortedExtremalKerrDomain4
            a₀ 2 (fun _ => 0) := by
        refine ⟨ExtremalKerrHorizonNonuniquenessImpl.BlackHoleUniqueness.abs_stereoY_lt_one_of_ne
                  hXY b, ?_⟩
        rw [← ExtremalKerrHorizonNonuniquenessImpl.BlackHoleUniqueness.dekBs_eq_distortedExtremalKerrB]
        exact hBs0_pos (z 1) (abs_lt.mp hz_bs) (stereoY b (z 2) (z 3))
          (ExtremalKerrHorizonNonuniquenessImpl.BlackHoleUniqueness.stereoY_mem_Ioo_neg_two_two
            b (z 2) (z 3))
      have hef : pullbackSym2_4 (efExtremalKerrCoordMap4 a₀)
          (standardIngoingEFExtremalKerrMetric4 a₀) (stereoToCylY4 b z) =
          ExtremalKerrHorizonNonuniquenessImpl.BlackHoleUniqueness.distortedExtremalKerrMetric4
            a₀ 2 (fun _ => 0) (stereoToCylY4 b z) :=
        ExtremalKerrHorizonNonuniquenessImpl.BlackHoleUniqueness.extremalKerrMetric4_eq_pullback_standardIngoingEF
          hmem
      have hpb : pullbackSym2_4 (stereoToCylY4 b)
          (pullbackSym2_4 (efExtremalKerrCoordMap4 a₀)
            (standardIngoingEFExtremalKerrMetric4 a₀)) z =
          pullbackSym2_4 (stereoToCylY4 b)
            (ExtremalKerrHorizonNonuniquenessImpl.BlackHoleUniqueness.distortedExtremalKerrMetric4
              a₀ 2 (fun _ => 0)) z := by
        show (jacobianMat4 (stereoToCylY4 b) z).transpose *
            (pullbackSym2_4 (efExtremalKerrCoordMap4 a₀)
              (standardIngoingEFExtremalKerrMetric4 a₀) (stereoToCylY4 b z)) *
            jacobianMat4 (stereoToCylY4 b) z = _
        rw [hef]
        rfl
      rw [hpb, hg0_eq b]
      exact hr0_cylY b z hz_col hz3
    · intro z hz
      exact
        (ExtremalKerrHorizonNonuniquenessImpl.BlackHoleUniqueness.extremal_kerr_horizon_local_vacuum_nonuniqueness
          ha₀ hN (q 0)).2.1.2.2 z hz
  · intro p b z hz j hj μ ν
    rw [hg0_eq b]
    exact
      (ExtremalKerrHorizonNonuniquenessImpl.BlackHoleUniqueness.extremal_kerr_horizon_local_vacuum_nonuniqueness
        ha₀ hN (q p)).2.2.1.2 k (fun m hm => evenMultipoleOf_zero_low k d p hm) b z hz j hj μ ν
  · intro p₁ p₂ hpne b₁ b₂ m hm z₀ hz₀ U₁ U₂ hz₀_mem hU₁ hU₂ ψ hiso
    have hne_i : ∃ i : Fin d, p₁ i ≠ p₂ i := by
      by_contra hall
      push Not at hall
      exact hpne (funext hall)
    obtain ⟨i, hi⟩ := hne_i
    let n₀ : ℕ := 2 * (k + 2 + i.1)
    have hn₀_mem : n₀ ∈ Finset.Icc 2 N := by
      refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
      · dsimp [n₀]; omega
      · dsimp [n₀, N]; have := i.2; omega
    have hq1 : q p₁ n₀ = p₁ i := evenMultipoleOf_apply_even k d p₁ i
    have hq2 : q p₂ n₀ = p₂ i := evenMultipoleOf_apply_even k d p₂ i
    have hpow : (-1 : ℝ) ^ n₀ = 1 := by
      dsimp [n₀]
      rw [pow_mul]
      norm_num
    have hne_q : ∃ n ∈ Finset.Icc 2 N, q p₁ n ≠ q p₂ n :=
      ⟨n₀, hn₀_mem, by rw [hq1, hq2]; exact hi⟩
    have hne_flip : ∃ n ∈ Finset.Icc 2 N, q p₁ n ≠ (-1 : ℝ) ^ n * q p₂ n :=
      ⟨n₀, hn₀_mem, by rw [hq1, hq2, hpow, one_mul]; exact hi⟩
    have hsub1 : U₁ ⊆
        ExtremalKerrHorizonNonuniquenessImpl.BlackHoleUniqueness.distortedExtremalKerrPolarDomain4
          b₁ a₀ N (q p₁) :=
      hU₁.trans ((hr_star_spec p₁).2.1 b₁).2.2
    have hsub2 : U₂ ⊆
        ExtremalKerrHorizonNonuniquenessImpl.BlackHoleUniqueness.distortedExtremalKerrPolarDomain4
          b₂ a₀ N (q p₂) :=
      hU₂.trans ((hr_star_spec p₂).2.1 b₂).2.2
    exact
      (ExtremalKerrHorizonNonuniquenessImpl.BlackHoleUniqueness.extremal_kerr_horizon_local_vacuum_nonuniqueness
        ha₀ hN (q p₁)).2.2.2.2.2 b₁ b₂ hm hne_q hne_flip hz₀ hz₀_mem hsub1 hsub2 ψ
        (bhu_isLocalIsometry4_of_challenge hiso)

end ExtremalKerrHorizonNonuniqueness

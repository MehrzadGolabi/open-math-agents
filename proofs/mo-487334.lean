import OMAStatements.S_mo_487334

-- The finite sum is the shift-one Cayley Gramian written without inverses.
-- See Megretski, MIT 6.242, Lecture 5, Theorem 5.5, linked in desk note 659027.
open Filter Set
open scoped Topology RealInnerProductSpace
open ContinuousLinearMap

namespace OMA.Mo487334

open OMA.S_mo_487334

private theorem nonnegative_of_decay {n p : ℕ} (A X : E n →L[ℝ] E n) (C : E n →L[ℝ] E p)
    (hdecay : ∀ v, ∃ z : ℝ → E n, z 0 = v ∧
      (∀ t, HasDerivAt z (A (z t)) t) ∧ Tendsto z atTop (𝓝 0))
    (heq : ∀ v, ⟪X (A v), v⟫ + ⟪X v, A v⟫ = -‖C v‖ ^ 2) :
    ∀ v, 0 ≤ ⟪X v, v⟫ := by
  intro v
  obtain ⟨z, hz0, hz', hzlim⟩ := hdecay v
  have hder (t : ℝ) : HasDerivAt (fun s => ⟪X (z s), z s⟫) (-‖C (z t)‖ ^ 2) t := by
    have hd := (X.hasFDerivAt.comp_hasDerivAt t (hz' t)).inner ℝ (hz' t)
    rw [← heq (z t), add_comm]
    exact hd
  have hmono : Antitone (fun t => ⟪X (z t), z t⟫) :=
    antitone_of_deriv_nonpos (fun t => (hder t).differentiableAt) (fun t => by
      rw [(hder t).deriv]
      exact neg_nonpos.mpr (sq_nonneg _))
  have hXlim : Tendsto (fun t => X (z t)) atTop (𝓝 0) := by
    simpa only [map_zero, Function.comp_def] using (X.continuous.tendsto (0 : E n)).comp hzlim
  have hlim : Tendsto (fun t => ⟪X (z t), z t⟫) atTop (𝓝 0) := by
    simpa only [inner_zero_right] using (hXlim.inner (𝕜 := ℝ) hzlim)
  simpa only [hz0] using hmono.le_of_tendsto hlim (0 : ℝ)

private theorem step_difference {n p : ℕ} (A X : E n →L[ℝ] E n) (C : E n →L[ℝ] E p)
    (heq : ∀ v, ⟪X (A v), v⟫ + ⟪X v, A v⟫ = -‖C v‖ ^ 2) (v : E n) :
    ⟪X ((1-A) v), (1-A) v⟫ - ⟪X ((1+A) v), (1+A) v⟫ = 2 * ‖C v‖ ^ 2 := by
  simp only [sub_apply, add_apply, one_apply_eq_self, map_sub, map_add, inner_sub_left,
    inner_sub_right, inner_add_left, inner_add_right]
  linarith [heq v]

private theorem cayley_commute {n : ℕ} (A : E n →L[ℝ] E n) : Commute (1-A) (1+A) := by
  exact (Commute.one_left (1+A)).sub_left ((Commute.one_right A).add_right (Commute.refl A))

private theorem mixed_add_sub {n p : ℕ} (A : E n →L[ℝ] E n) (C : E n →L[ℝ] E p)
    (v : E n) (k l : ℕ)
    (hq : C ((((1+A)^(k+1)) * (1-A)^l) v) = 0)
    (hp : C ((((1+A)^k) * (1-A)^(l+1)) v) = 0) :
    C ((((1+A)^k) * (1-A)^l) v) = 0 ∧
      C ((((1+A)^k) * (1-A)^l) (A v)) = 0 := by
  let T := (1+A)^k * (1-A)^l
  have hq' : C (T ((1+A) v)) = 0 := by
    have hop : T * (1+A) = (1+A)^(k+1) * (1-A)^l := by
      dsimp [T]
      rw [mul_assoc, ((cayley_commute A).pow_left l).eq, ← mul_assoc, ← pow_succ]
    rw [← mul_apply_eq_comp T (1+A) v, hop, hq]
  have hp' : C (T ((1-A) v)) = 0 := by
    have hop : T * (1-A) = (1+A)^k * (1-A)^(l+1) := by
      simp only [T, pow_succ (1-A) l, mul_assoc]
    rw [← mul_apply_eq_comp T (1-A) v, hop, hp]
  simp only [add_apply, sub_apply, one_apply_eq_self, map_add, map_sub] at hq' hp'
  constructor
  · change C (T v) = 0
    have h : (2 : ℝ) • C (T v) = 0 := by
      rw [two_smul]
      calc
        C (T v) + C (T v) = (C (T v) + C (T (A v))) + (C (T v) - C (T (A v))) := by abel
        _ = 0 := by rw [hq', hp', add_zero]
    exact (smul_eq_zero.mp h).resolve_left (by norm_num)
  · change C (T (A v)) = 0
    have h : (2 : ℝ) • C (T (A v)) = 0 := by
      rw [two_smul]
      calc
        C (T (A v)) + C (T (A v)) =
            (C (T v) + C (T (A v))) - (C (T v) - C (T (A v))) := by abel
        _ = 0 := by rw [hq', hp', sub_zero]
    exact (smul_eq_zero.mp h).resolve_left (by norm_num)

private theorem observe_powers {n p : ℕ} (A : E n →L[ℝ] E n) (C : E n →L[ℝ] E p)
    (d : ℕ) (v : E n)
    (h : ∀ k l : ℕ, k+l=d → C ((((1+A)^k) * (1-A)^l) v) = 0) :
    ∀ j ≤ d, C ((A^j) v) = 0 := by
  induction d generalizing v with
  | zero =>
    intro j hj
    have hj0 : j = 0 := by omega
    simpa [hj0] using h 0 0 (by omega)
  | succ d ih =>
    have hsmall (k l : ℕ) (hkl : k+l=d) :=
      mixed_add_sub A C v k l (h (k+1) l (by omega)) (h k (l+1) (by omega))
    intro j hj
    cases j with
    | zero => exact ih v (fun k l hkl => (hsmall k l hkl).1) 0 (Nat.zero_le _)
    | succ j =>
      simpa only [pow_succ, mul_apply_eq_comp] using
        ih (A v) (fun k l hkl => (hsmall k l hkl).2) j (by omega)

private theorem energy_positive {d p : ℕ} (A : E (d+1) →L[ℝ] E (d+1))
    (C : E (d+1) →L[ℝ] E p)
    (hobs : ∀ v, (∀ j : ℕ, j ≤ d → C ((A^j) v) = 0) → v = 0) {v : E (d+1)}
    (hv : v ≠ 0) : 0 < energy A C v := by
  unfold energy
  by_contra! hnonpos
  apply hv
  apply hobs
  apply observe_powers A C d v
  intro k l hkl
  have hkd : k ≤ d := by omega
  have hpow : d-k = l := by omega
  have hterm : ‖C ((((1+A)^k) * (1-A)^(d-k)) v)‖ ^ 2 ≤ 0 :=
    (Finset.single_le_sum (f := fun k => ‖C ((((1+A)^k) * (1-A)^(d-k)) v)‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_range.mpr (by omega : k < d+1))).trans hnonpos
  rw [hpow] at hterm
  exact norm_eq_zero.mp (le_antisymm (by nlinarith) (norm_nonneg _))

private theorem telescoping {d p : ℕ} (A X : E (d+1) →L[ℝ] E (d+1))
    (C : E (d+1) →L[ℝ] E p)
    (heq : ∀ v, ⟪X (A v), v⟫ + ⟪X v, A v⟫ = -‖C v‖ ^ 2) (v : E (d+1)) :
    ⟪X (((1-A)^(d+1)) v), ((1-A)^(d+1)) v⟫ -
      ⟪X (((1+A)^(d+1)) v), ((1+A)^(d+1)) v⟫ = 2 * energy A C v := by
  let P := 1-A
  let Q := 1+A
  let q (z : E (d+1)) : ℝ := ⟪X z, z⟫
  let u (k : ℕ) : ℝ := q ((Q^k * P^(d+1-k)) v)
  change q ((P^(d+1)) v) - q ((Q^(d+1)) v) = _
  have hu0 : u 0 = q ((P^(d+1)) v) := by simp [u]
  have huN : u (d+1) = q ((Q^(d+1)) v) := by simp [u]
  rw [← hu0, ← huN, energy, Finset.mul_sum]
  have hs (k : ℕ) (hk : k ∈ Finset.range (d+1)) :
      u k - u (k+1) = 2 * ‖C ((Q^k * P^(d-k)) v)‖ ^ 2 := by
    have hk' := Finset.mem_range.mp hk
    have h₀ : d+1-k = d-k+1 := by omega
    have h₁ : d+1-(k+1) = d-k := by omega
    have hP : P * (Q^k * P^(d-k)) = Q^k * P^(d+1-k) := by
      rw [← mul_assoc, ((cayley_commute A).pow_right k).eq, mul_assoc, h₀, pow_succ']
    have hQ : Q * (Q^k * P^(d-k)) = Q^(k+1) * P^(d+1-(k+1)) := by
      rw [h₁, pow_succ', mul_assoc]
    have hPv := congrArg (fun f : E (d+1) →L[ℝ] E (d+1) => f v) hP
    have hQv := congrArg (fun f : E (d+1) →L[ℝ] E (d+1) => f v) hQ
    simp only [mul_apply_eq_comp P, mul_apply_eq_comp Q] at hPv hQv
    have he := step_difference A X C heq ((Q^k * P^(d-k)) v)
    change q (P ((Q^k * P^(d-k)) v)) - q (Q ((Q^k * P^(d-k)) v)) = _ at he
    simpa only [u, hPv, hQv] using he
  calc
    u 0 - u (d+1) = ∑ k ∈ Finset.range (d+1), (u k - u (k+1)) := by
      induction (d+1) with
      | zero => simp
      | succ N ih => rw [Finset.sum_range_succ, ← ih]; ring
    _ = _ := Finset.sum_congr rfl hs

private theorem energy_smul {d p : ℕ} (A : E (d+1) →L[ℝ] E (d+1))
    (C : E (d+1) →L[ℝ] E p) (r : ℝ) (v : E (d+1)) :
    energy A C (r • v) = |r| ^ 2 * energy A C v := by
  simp only [energy, map_smul, norm_smul, Real.norm_eq_abs, mul_pow, Finset.mul_sum]

end OMA.Mo487334

open OMA.Mo487334 OMA.S_mo_487334 in
theorem OMA.solution : type_of% @OMA.S_mo_487334.main := by
  intro d p A X C hdecay hobs _ heq
  let μ := sInf (energy A C '' Metric.sphere 0 1)
  let P := (1-A)^(d+1)
  have hnonneg := nonnegative_of_decay A X C hdecay heq
  have henergy {v : E (d+1)} (hv : v ≠ 0) := energy_positive A C hobs hv
  have hlower (v : E (d+1)) : 2 * energy A C v ≤ ⟪X (P v), P v⟫ := by
    have ht := telescoping A X C heq v
    have hq := hnonneg (((1+A)^(d+1)) v)
    exact (le_sub_iff_add_le.mp ht.ge).trans' (le_add_of_nonneg_right hq)
  have hPsurj : Function.Surjective P := by
    have hi : Function.Injective P.toLinearMap := by
      apply (injective_iff_map_eq_zero P.toLinearMap).mpr
      intro v hv
      by_contra hne
      have hpos := henergy hne
      have hlow := hlower v
      change P v = 0 at hv
      rw [hv, map_zero, inner_zero_right] at hlow
      linarith
    exact LinearMap.injective_iff_surjective.mp hi
  have hcont : Continuous (energy A C) := by
    unfold energy
    exact continuous_finsetSum _ fun k _ =>
      (C.continuous.comp (((1+A)^k) * (1-A)^(d-k)).continuous).norm.pow 2
  have hsph : (Metric.sphere (0 : E (d+1)) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨m, hm, hmin⟩ := (isCompact_sphere (0 : E (d+1)) 1).exists_isMinOn hsph hcont.continuousOn
  have hμ : μ = energy A C m := by
    apply IsLeast.csInf_eq
    exact ⟨mem_image_of_mem _ hm, fun _ ⟨v, hv, he⟩ => he ▸ hmin hv⟩
  have hμpos : 0 < μ := by
    rw [hμ]
    apply henergy
    intro hn
    have hnrm := mem_sphere_zero_iff_norm.mp hm
    rw [hn, norm_zero] at hnrm
    norm_num at hnrm
  have hμle (v : E (d+1)) : μ * ‖v‖ ^ 2 ≤ energy A C v := by
    by_cases hv : v = 0
    · subst v
      simp only [energy, map_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero,
        Finset.sum_const_zero, le_refl]
    · have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let u := ‖v‖⁻¹ • v
      have hu : u ∈ Metric.sphere (0 : E (d+1)) 1 := by
        apply mem_sphere_zero_iff_norm.mpr
        simp [u, norm_smul, hn.ne']
      have hscale := energy_smul A C ‖v‖ u
      have huv : ‖v‖ • u = v := by simp [u, smul_smul, hn.ne']
      rw [huv, abs_of_pos hn] at hscale
      rw [hscale, hμ, mul_comm (energy A C m)]
      exact mul_le_mul_of_nonneg_left (hmin hu) (sq_nonneg _)
  have hden : 0 < 1 + ‖P‖ ^ 2 := by positivity
  change 0 < 2 * μ / (1 + ‖P‖ ^ 2) ∧ _
  refine ⟨div_pos (by positivity) hden, ?_⟩
  intro v
  obtain ⟨w, rfl⟩ := hPsurj v
  have hop : ‖P w‖ ^ 2 ≤ (1 + ‖P‖ ^ 2) * ‖w‖ ^ 2 := by
    calc
      ‖P w‖ ^ 2 ≤ (‖P‖ * ‖w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (P.le_opNorm w) 2
      _ ≤ (1 + ‖P‖ ^ 2) * ‖w‖ ^ 2 := by rw [mul_pow]; gcongr; linarith
  calc
    bound A C * ‖P w‖ ^ 2 ≤ (2 * μ / (1 + ‖P‖ ^ 2)) * ((1 + ‖P‖ ^ 2) * ‖w‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hop (div_pos (by positivity) hden).le
    _ = 2 * (μ * ‖w‖ ^ 2) := by field_simp
    _ ≤ 2 * energy A C w := by gcongr; exact hμle w
    _ ≤ ⟪X (P w), P w⟫ := hlower w

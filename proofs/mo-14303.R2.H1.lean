import OMAReductions.R_mo_14303_R2
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt

open MeasureTheory Set Filter
open scoped Topology

private noncomputable def tent (y : ℝ) : ℝ :=
  1 - |y - 2 * (⌊y / 2⌋ : ℤ) - 1|

private theorem tent_bounds (y : ℝ) : 0 ≤ tent y ∧ tent y ≤ 1 := by
  have hlo := Int.floor_le (y / 2)
  have hhi := Int.lt_floor_add_one (y / 2)
  unfold tent
  exact ⟨sub_nonneg.mpr (abs_le.mpr ⟨by linarith, by linarith⟩),
    sub_le_self _ (abs_nonneg _)⟩

private theorem tent_double_cell (n : ℤ) (y : ℝ)
    (hy : y ∈ Icc (2 * (n : ℝ)) (2 * (n : ℝ) + 2)) :
    tent y = 1 - |y - 2 * (n : ℝ) - 1| := by
  rcases hy.2.lt_or_eq with hlt | rfl
  · have hfloor : ⌊y / 2⌋ = n := Int.floor_eq_on_Ico n _ ⟨by linarith [hy.1], by linarith⟩
    simp only [tent, hfloor]
  · have hdiv : ((2 * (n : ℝ) + 2) / 2) = ((n + 1 : ℤ) : ℝ) := by push_cast; ring
    unfold tent
    rw [hdiv, Int.floor_intCast, Int.cast_add, Int.cast_one]
    have h₁ : 2 * (n : ℝ) + 2 - 2 * ((n : ℝ) + 1) - 1 = -1 := by ring
    have h₂ : 2 * (n : ℝ) + 2 - 2 * (n : ℝ) - 1 = 1 := by ring
    rw [h₁, h₂, abs_neg]

private theorem tent_continuous : Continuous tent := by
  let cells (n : ℤ) := Icc (2 * (n : ℝ)) (2 * (n : ℝ) + 2)
  have hcover : (⋃ n, cells n) = univ := by
    apply eq_univ_of_forall
    intro y
    refine mem_iUnion.mpr ⟨⌊y / 2⌋, ?_⟩
    exact ⟨by linarith [Int.floor_le (y / 2)], by linarith [Int.lt_floor_add_one (y / 2)]⟩
  have hlocal : LocallyFinite cells := by
    intro y
    refine ⟨Ioo (y - 1) (y + 1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
    refine (finite_Icc (⌊y / 2⌋ - 2) (⌊y / 2⌋ + 2)).subset ?_
    rintro n ⟨z, hz, hnear⟩
    have hlo : (⌊y / 2⌋ : ℝ) - 2 ≤ (n : ℝ) := by
      linarith [Int.floor_le (y / 2), hz.2, hnear.1]
    have hhi : (n : ℝ) ≤ (⌊y / 2⌋ : ℝ) + 2 := by
      linarith [Int.lt_floor_add_one (y / 2), hz.1, hnear.2]
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  refine hlocal.continuous hcover (fun _ => isClosed_Icc) (fun n => ?_)
  exact (show Continuous (fun y : ℝ => 1 - |y - 2 * (n : ℝ) - 1|) by fun_prop).continuousOn.congr
    (fun y hy => tent_double_cell n y hy)

private theorem tent_cell (n : ℤ) (y : ℝ) (hy : y ∈ Icc (n : ℝ) ((n : ℝ) + 1)) :
    tent y = tent n + (-1 : ℝ) ^ n * (y - n) := by
  let m : ℤ := n / 2
  have hdecomp : n % 2 + 2 * m = n := Int.emod_add_mul_ediv n 2
  have hformula (z : ℝ) (hz : z ∈ Icc (n : ℝ) ((n : ℝ) + 1)) :
      tent z = 1 - |z - 2 * (m : ℝ) - 1| := by
    have hrem : 0 ≤ (n % 2 : ℤ) ∧ n % 2 ≤ 1 := by omega
    have hl : (0 : ℝ) ≤ ((n % 2 : ℤ) : ℝ) := by exact_mod_cast hrem.1
    have hh : (((n % 2 : ℤ) : ℝ)) ≤ 1 := by exact_mod_cast hrem.2
    have hd : (((n % 2 : ℤ) : ℝ)) + 2 * (m : ℝ) = (n : ℝ) := by exact_mod_cast hdecomp
    exact tent_double_cell m z ⟨by linarith [hz.1], by linarith [hz.2]⟩
  rw [hformula y hy, hformula n ⟨le_rfl, by linarith⟩]
  rcases show n % 2 = 0 ∨ n % 2 = 1 by omega with h | h
  · have hn : n = m + m := by omega
    have hd : (n : ℝ) = 2 * (m : ℝ) := by exact_mod_cast (show n = 2 * m by omega)
    rw [Even.neg_one_zpow (show Even n from ⟨m, hn⟩),
      abs_of_nonpos (by linarith [hy.2]), abs_of_nonpos (by linarith)]
    ring
  · have hn : n = 2 * m + 1 := by omega
    have hd : (n : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hn
    rw [Odd.neg_one_zpow (show Odd n from ⟨m, hn⟩),
      abs_of_nonneg (by linarith [hy.1]), abs_of_nonneg (by linarith)]
    ring

private theorem primitive_orderIso (f : ℝ → ℝ) (hf : Continuous f) (c a k : ℝ)
    (hc : 0 < c) (hlower : ∀ y, c ≤ f y) :
    ∃ F : ℝ ≃o ℝ, ∀ y, F y = k + ∫ z in a..y, f z := by
  let T (y : ℝ) := k + ∫ z in a..y, f z
  have hder (y : ℝ) : HasDerivAt T (f y) y :=
    (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable a y)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt).const_add k
  have hcont : Continuous T := continuous_iff_continuousAt.mpr (fun y => (hder y).continuousAt)
  have hbound (s t : ℝ) (hst : s ≤ t) : (t - s) * c ≤ T t - T s := by
    have hb := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ => c) hst
      (continuous_const.intervalIntegrable s t) (hf.intervalIntegrable s t) (fun z _ => hlower z)
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hf.intervalIntegrable a s) (hf.intervalIntegrable s t)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hb
    dsimp [T]
    linarith
  have hmono : StrictMono T := by
    intro s t hst
    have := hbound s t hst.le
    linarith [mul_pos (sub_pos.mpr hst) hc]
  have hsurj : Function.Surjective T := by
    intro w
    let r := (|w - k| + 1) / c
    have hr : 0 < r := div_pos (by positivity) hc
    have hrc : r * c = |w - k| + 1 := div_mul_cancel₀ _ hc.ne'
    have hTa : T a = k := by simp [T]
    have hl := hbound (a - r) a (by linarith)
    have hh := hbound a (a + r) (by linarith)
    rw [hTa, show a - (a - r) = r by ring, hrc] at hl
    rw [hTa, show a + r - a = r by ring, hrc] at hh
    obtain ⟨y, _, hy⟩ := intermediate_value_Icc (show a - r ≤ a + r by linarith)
      hcont.continuousOn (show w ∈ Icc (T (a - r)) (T (a + r)) from
        ⟨by linarith [neg_abs_le (w - k)], by linarith [le_abs_self (w - k)]⟩)
    exact ⟨y, hy⟩
  exact ⟨hmono.orderIsoOfSurjective T hsurj, fun _ => rfl⟩

private theorem acceleration_integrable {x : ℝ → ℝ} (hx : Continuous x) (s t : ℝ) :
    IntervalIntegrable (fun r => (-1 : ℝ) ^ (⌊r⌋ + ⌊x r⌋)) volume s t := by
  have hmeas : Measurable (fun r => (-1 : ℝ) ^ (⌊r⌋ + ⌊x r⌋)) :=
    (measurable_of_countable (fun z : ℤ => (-1 : ℝ) ^ z)).comp
      (Int.measurable_floor.add (Int.measurable_floor.comp hx.measurable))
  apply intervalIntegrable_iff.mpr
  refine IntegrableOn.of_bound (by simp [Real.volume_uIoc]) hmeas.aestronglyMeasurable 1 ?_
  exact Filter.Eventually.of_forall fun r => by simp [norm_zpow]

theorem OMA.solution : OMA.R_mo_14303_R2.H1 := by
  change ∀ (k : ℤ) (a b u : ℝ), 0 < u → 2 * tent (a + k) < u ^ 2 → a ≤ b → _
  intro k a b u hu henergy _hab htime
  let E := u ^ 2 - 2 * tent (a + k)
  let W (y : ℝ) := Real.sqrt (E + 2 * tent (y + k))
  have hE : 0 < E := sub_pos.mpr henergy
  have hpos (y : ℝ) : 0 < E + 2 * tent (y + k) := by linarith [(tent_bounds (y + k)).1]
  have hW (y : ℝ) : 0 < W y := Real.sqrt_pos.2 (hpos y)
  have hWc : Continuous W := Real.continuous_sqrt.comp
    (continuous_const.add (continuous_const.mul (tent_continuous.comp (continuous_id.add continuous_const))))
  let f (y : ℝ) := (W y)⁻¹
  have hfc : Continuous f := hWc.inv₀ (fun y => (hW y).ne')
  have hC : 0 < Real.sqrt (E + 2) := Real.sqrt_pos.mpr (by linarith)
  have hfl (y : ℝ) : (Real.sqrt (E + 2))⁻¹ ≤ f y :=
    inv_anti₀ (hW y) (Real.sqrt_le_sqrt (by linarith [(tent_bounds (y + k)).2]))
  obtain ⟨F, hF⟩ := primitive_orderIso f hfc _ a k (inv_pos.mpr hC) hfl
  let x : ℝ → ℝ := F.symm
  let v (t : ℝ) := W (x t)
  have hxc : Continuous x := F.symm.continuous
  have hvc : Continuous v := hWc.comp hxc
  have xa : x k = a := by
    have h : F a = k := by simp [hF]
    rw [← h]
    exact F.symm_apply_apply a
  have xb : x ((k : ℝ) + 1) = b := by
    have hclock : (∫ y in a..b, f y) = 1 := by
      change (∫ y in a..b, (Real.sqrt (u ^ 2 + 2 * (tent (y + k) - tent (a + k))))⁻¹) = 1 at htime
      convert htime using 1
      apply intervalIntegral.integral_congr
      intro y _
      dsimp [f, W, E]
      congr 2
      ring
    have h : F b = (k : ℝ) + 1 := by
      rw [hF, hclock]
    rw [← h]
    exact F.symm_apply_apply b
  have va : v k = u := by
    simp only [v, xa, W, E, sub_add_cancel]
    exact Real.sqrt_sq hu.le
  have vb : v ((k : ℝ) + 1) = Real.sqrt (u ^ 2 + 2 * (tent (b + k) - tent (a + k))) := by
    simp only [v, xb, W, E]
    congr 1
    ring
  have hxd (t : ℝ) : HasDerivAt x (v t) t := by
    have hd : HasDerivAt (F : ℝ → ℝ) (f (x t)) (x t) := by
      rw [show (F : ℝ → ℝ) = (fun y => k + ∫ z in a..y, f z) from funext hF]
      exact (intervalIntegral.integral_hasDerivAt_right (hfc.intervalIntegrable a (x t))
        hfc.stronglyMeasurable.stronglyMeasurableAtFilter hfc.continuousAt).const_add (k : ℝ)
    simpa only [f, inv_inv, v] using HasDerivAt.of_local_left_inverse hxc.continuousAt hd
      (inv_ne_zero (hW (x t)).ne') (Eventually.of_forall F.apply_symm_apply)
  have hvd (s : ℝ) (hs : s ∈ Ioo (k : ℝ) ((k : ℝ) + 1)) :
      HasDerivWithinAt v ((-1 : ℝ) ^ (⌊s⌋ + ⌊x s⌋)) (Ioi s) s := by
    let n : ℤ := ⌊x s + (k : ℝ)⌋
    have hn : n = ⌊s⌋ + ⌊x s⌋ := by
      rw [show ⌊s⌋ = k from Int.floor_eq_on_Ico k s ⟨hs.1.le, hs.2⟩]
      exact (Int.floor_add_intCast (x s) k).trans (add_comm _ _)
    have hcell : x s + (k : ℝ) ∈ Icc (n : ℝ) ((n : ℝ) + 1) :=
      ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩
    let P (t : ℝ) := tent n + (-1 : ℝ) ^ n * (x t + (k : ℝ) - n)
    have hP (t : ℝ) (ht : x t + (k : ℝ) ∈ Icc (n : ℝ) ((n : ℝ) + 1)) :
        P t = tent (x t + k) := (tent_cell n _ ht).symm
    have hnear : ∀ᶠ t in 𝓝[Ioi s] s, x t + (k : ℝ) ∈ Icc (n : ℝ) ((n : ℝ) + 1) := by
      have hupper : ∀ᶠ t in 𝓝 s, x t + (k : ℝ) < (n : ℝ) + 1 :=
        (hxc.add continuous_const).continuousAt.eventually_lt continuousAt_const (Int.lt_floor_add_one _)
      filter_upwards [hupper.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht hst
      exact ⟨hcell.1.trans (add_le_add_left (F.symm.monotone hst.le) _), ht.le⟩
    have hPder : HasDerivAt P ((-1 : ℝ) ^ n * v s) s :=
      (HasDerivAt.const_mul ((-1 : ℝ) ^ n) (((hxd s).add_const (k : ℝ)).sub_const (n : ℝ))).const_add (tent n)
    have hraw := ((HasDerivAt.const_mul (2 : ℝ) hPder).const_add E).sqrt
      (show E + 2 * P s ≠ 0 by rw [hP s hcell]; exact (hpos (x s)).ne')
    rw [hP s hcell] at hraw
    have hcoef : 2 * ((-1 : ℝ) ^ n * v s) / (2 * Real.sqrt (E + 2 * tent (x s + k))) =
        (-1 : ℝ) ^ n := by
      change 2 * ((-1 : ℝ) ^ n * v s) / (2 * v s) = _
      have hvne : v s ≠ 0 := (hW (x s)).ne'
      field_simp
    rw [hcoef, hn] at hraw
    apply hraw.hasDerivWithinAt.congr_of_eventuallyEq
    · filter_upwards [hnear] with t ht
      exact congrArg (fun q => Real.sqrt (E + 2 * q)) (hP t ht).symm
    · exact congrArg (fun q => Real.sqrt (E + 2 * q)) (hP s hcell).symm
  refine ⟨x, v, hxc.continuousOn, hvc.continuousOn, xa, xb, va, ?_, ?_⟩
  · exact vb
  · intro t ht
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hxc.continuousOn
      (fun s _ => hxd s) (hvc.intervalIntegrable _ _)
    have hj := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 hvc.continuousOn
      (fun s hs => hvd s ⟨hs.1, hs.2.trans_le ht.2⟩) (acceleration_integrable hxc _ _)
    rw [hi, hj, xa, va]
    exact ⟨by ring, by ring⟩


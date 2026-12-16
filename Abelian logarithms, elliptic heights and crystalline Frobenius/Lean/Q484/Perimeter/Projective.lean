import Q484.Perimeter.Coordinates

namespace Q484.Perimeter.Chart

variable {x a b p q : ℝ × ℝ} (c : Chart x)

private theorem agree (ha : 0 < c.s (a-x)) (hp : 0 < c.s (p-x))
    (hu : c.U a = c.U p) (hr : c.R a = c.R p) : a = p := by
  have hs : c.s (a-x) = c.s (p-x) := by
    unfold R at hr
    simpa using congrArg (fun t : ℝ => t⁻¹) hr
  unfold U at hu
  rw [hs] at hu
  have ht : c.t (a-x) = c.t (p-x) := by
    have he := congrArg (fun r => r * c.s (p-x)) hu
    change c.t (a-x) / c.s (p-x) * c.s (p-x) =
      c.t (p-x) / c.s (p-x) * c.s (p-x) at he
    rwa [div_mul_cancel₀ _ hp.ne', div_mul_cancel₀ _ hp.ne'] at he
  have hsub : a-x = p-x := c.inj (Prod.ext hs ht)
  simpa using congrArg (fun y => y + x) hsub

private theorem lift_chord (ha : 0 < c.s (a-x)) (hb : 0 < c.s (b-x))
    {w : ℝ × ℝ} (h : w ∈ segment ℝ (c.U a,c.R a) (c.U b,c.R b)) :
    ∃ z, z ∈ segment ℝ a b ∧ 0 < c.s (z-x) ∧ c.U z = w.1 ∧ c.R z = w.2 := by
  obtain ⟨i,j,hi,hj,hij,rfl⟩ := h
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have ra : 0 < c.R a := inv_pos.mpr ha
  have rb : 0 < c.R b := inv_pos.mpr hb
  let r := i * c.R a + j * c.R b
  have hr : 0 < r := by
    unfold r
    rcases hi.eq_or_lt with h0 | h0
    · have hj' : 0 < j := by linarith
      exact add_pos_of_nonneg_of_pos (mul_nonneg hi ra.le) (mul_pos hj' rb)
    · exact add_pos_of_pos_of_nonneg (mul_pos h0 ra) (mul_nonneg hj rb.le)
  let u := i * c.R a / r
  let v := j * c.R b / r
  have huv : u + v = 1 := by
    unfold u v
    rw [← add_div]
    exact div_self hr.ne'
  let z := u • a + v • b
  have hz : z - x = u • (a-x) + v • (b-x) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, huv, one_smul]
  have hs : c.s (z-x) = 1 / r := by
    rw [hz, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hua : u * c.s (a-x) = i / r := by
      unfold u R
      field_simp [ha.ne', hr.ne']
    have hvb : v * c.s (b-x) = j / r := by
      unfold v R
      field_simp [hb.ne', hr.ne']
    rw [hua, hvb, ← add_div, hij]
  refine ⟨z, ⟨u,v,div_nonneg (mul_nonneg hi ra.le) hr.le,
    div_nonneg (mul_nonneg hj rb.le) hr.le,huv,rfl⟩, by rw [hs]; exact one_div_pos.mpr hr, ?_, ?_⟩
  · unfold U
    rw [hs, hz, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    unfold u v R
    field_simp [ha.ne', hb.ne', hr.ne']
  · change (c.s (z-x))⁻¹ = r
    rw [hs, one_div, inv_inv]

theorem segment_pull (ha : 0 < c.s (a-x)) (hb : 0 < c.s (b-x)) (hp : 0 < c.s (p-x))
    (h : (c.U p,c.R p) ∈ segment ℝ (c.U a,c.R a) (c.U b,c.R b)) :
    p ∈ segment ℝ a b := by
  obtain ⟨z,hz,hs,hu,hr⟩ := c.lift_chord ha hb h
  exact (c.agree hs hp hu hr) ▸ hz

theorem chord_pull (ha : 0 < c.s (a-x)) (hb : 0 < c.s (b-x))
    (hp : 0 < c.s (p-x)) (hq : 0 < c.s (q-x))
    (h : ∃ w, w ∈ segment ℝ (c.U a,c.R a) (c.U b,c.R b) ∧
      w ∈ segment ℝ (c.U p,c.R p) (c.U q,c.R q)) :
    ∃ z, z ∈ segment ℝ a b ∧ z ∈ segment ℝ p q := by
  obtain ⟨w,hw,hw'⟩ := h
  obtain ⟨z,hz,hs,hu,hr⟩ := c.lift_chord ha hb hw
  exact ⟨z,hz,c.segment_pull hp hq hs (by rw [hu, hr]; exact hw')⟩

theorem radial_member (ha : 0 < c.s (a-x)) (hp : 0 < c.s (p-x))
    (h : c.U a = c.U p) (hr : c.R p ≤ c.R a) : a ∈ segment ℝ x p := by
  have ra : 0 < c.R a := inv_pos.mpr ha
  have rp : 0 < c.R p := inv_pos.mpr hp
  let k := c.R p / c.R a
  have hk : 0 < k := div_pos rp ra
  have hk' : k ≤ 1 := (div_le_one ra).mpr hr
  have hs : 0 < c.s (x + k • (p-x) - x) := by
    rw [add_sub_cancel_left, map_smul, smul_eq_mul]
    exact mul_pos hk hp
  have he : a = x + k • (p-x) := by
    apply c.agree ha hs
    · rw [c.U_radial p hk, h]
    · rw [c.R_radial p hk]
      unfold k
      field_simp
  refine ⟨1-k,k,sub_nonneg.mpr hk',hk.le,sub_add_cancel _ _,?_⟩
  rw [he, sub_smul, one_smul, smul_sub]
  abel

theorem chord_hit (ha : 0 < c.s (a-x)) (hb : 0 < c.s (b-x)) (hp : 0 < c.s (p-x))
    (hap : c.U a ≤ c.U p) (hpb : c.U p ≤ c.U b) {m k : ℝ}
    (ea : c.R a = m * c.U a + k) (eb : c.R b = m * c.U b + k)
    (ep : c.R p ≤ m * c.U p + k) :
    ∃ z, z ∈ segment ℝ x p ∧ z ∈ segment ℝ a b := by
  have hw : (c.U p, m * c.U p + k) ∈ segment ℝ (c.U a,c.R a) (c.U b,c.R b) := by
    rcases (hap.trans hpb).eq_or_lt with he | he
    · have e := le_antisymm hap (hpb.trans he.ge)
      rw [← e, ← ea]
      exact left_mem_segment ℝ _ _
    let u := (c.U b - c.U p) / (c.U b - c.U a)
    let v := (c.U p - c.U a) / (c.U b - c.U a)
    have hd := sub_pos.mpr he
    have hs : u + v = 1 := by
      unfold u v
      rw [← add_div, div_eq_iff hd.ne']
      ring
    have ht : u * c.U a + v * c.U b = c.U p := by
      unfold u v
      field_simp
      ring
    refine ⟨u,v,div_nonneg (sub_nonneg.mpr hpb) hd.le,
      div_nonneg (sub_nonneg.mpr hap) hd.le,hs,?_⟩
    apply Prod.ext
    · exact ht
    · change u * c.R a + v * c.R b = m * c.U p + k
      rw [ea, eb]
      linear_combination m * ht + k * hs
  obtain ⟨z,hz,hs,hu,hr⟩ := c.lift_chord ha hb hw
  exact ⟨z,c.radial_member hs hp hu (ep.trans_eq hr.symm),hz⟩

end Q484.Perimeter.Chart

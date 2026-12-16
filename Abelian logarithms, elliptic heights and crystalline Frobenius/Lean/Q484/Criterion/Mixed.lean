import Mathlib

namespace Q484.Criterion

/- Heights_Frobenius, lines 1347–48. The subgroups are the roots of unity
and the rational powers of p. The choice of representatives with the
prescribed valuation is supplied by the local field construction. -/
theorem mixed_normalize_independent {ι G : Type*} [Fintype ι] [CommGroup G]
    (tors powers : Subgroup G) (a b : ι → G) (hb : ∀ i, b i ∈ powers)
    (hind : ∀ m : ι → ℤ, (∏ i, a i ^ m i) ∈ tors ⊔ powers → m = 0)
    (m : ι → ℤ) (h : (∏ i, (a i / b i) ^ m i) ∈ tors) : m = 0 := by
  apply hind
  simp only [div_zpow, Finset.prod_div_distrib] at h
  have h₁ : (∏ i, a i ^ m i) / (∏ i, b i ^ m i) ∈ tors ⊔ powers :=
    (show tors ≤ tors ⊔ powers from le_sup_left) h
  have h₂ : (∏ i, b i ^ m i) ∈ tors ⊔ powers :=
    (show powers ≤ tors ⊔ powers from le_sup_right)
      (powers.prod_mem fun i _ => powers.zpow_mem (hb i) _)
  simpa only [div_mul_cancel] using (tors ⊔ powers).mul_mem h₁ h₂

theorem mixed_normalize_log {G V : Type*} [CommGroup G] [AddCommGroup V]
    (logp : G →* Multiplicative V) (powers : Subgroup G)
    (h : powers ≤ logp.ker) (a b : G) (hb : b ∈ powers) :
    logp (a / b) = logp a := by
  have he : logp b = 1 := h hb
  rw [map_div, he, div_one]

theorem mixed_normalize_unit {G : Type*} [CommGroup G]
    (v : G →* Multiplicative ℚ) (a b : G) (h : v b = v a) :
    v (a / b) = 1 := by
  rw [map_div, h]
  exact div_eq_one.mpr rfl

/- The geometric input is constancy of the induced map to the torus
quotient by the vertical fiber. Its algebraicity and properness argument
remain to be supplied. Only maps whose graphs contain the projected
subgroup occur in this hypothesis. -/
theorem mixed_goursat_top {A T : Type*} [CommGroup A] [CommGroup T]
    (H : Subgroup (A × T))
    (left : ∀ a : A, ∃ t : T, (a, t) ∈ H)
    (right : ∀ t : T, ∃ a : A, (a, t) ∈ H)
    (proper : ∀ (K : Subgroup T) (f : A →* T ⧸ K),
      (∀ a t, (a, t) ∈ H → f a = QuotientGroup.mk' K t) →
      ∀ a, f a = 1) : H = ⊤ := by
  let K := H.comap (MonoidHom.inr A T)
  let q := QuotientGroup.mk' K
  have ker : q.ker = K := QuotientGroup.ker_mk' K
  have same (a : A) (s t : T) (hs : (a, s) ∈ H) (ht : (a, t) ∈ H) :
      q s = q t := by
    apply div_eq_one.mp
    rw [← map_div]
    change s / t ∈ q.ker
    rw [ker]
    change ((1 : A), s / t) ∈ H
    have hd : (a / a, s / t) ∈ H := H.div_mem hs ht
    simpa using hd
  choose lift hlift using left
  let f : A →* T ⧸ K :=
    { toFun := fun a => q (lift a)
      map_one' := (same 1 _ 1 (hlift 1) H.one_mem).trans (map_one q)
      map_mul' := fun a b => (same (a * b) _ (lift a * lift b)
        (hlift _) (H.mul_mem (hlift a) (hlift b))).trans (map_mul q _ _) }
  have graph : ∀ a t, (a, t) ∈ H → f a = q t :=
    fun a t ht => same a _ t (hlift a) ht
  have vertical (t : T) : ((1 : A), t) ∈ H := by
    obtain ⟨a, ha⟩ := right t
    have ht : q t = 1 := (graph a t ha).symm.trans (proper K f graph a)
    change t ∈ K
    rw [← ker]
    exact ht
  apply top_unique
  rintro ⟨a, t⟩ _
  have hh : (a * 1, lift a * (t / lift a)) ∈ H :=
    H.mul_mem (hlift a) (vertical (t / lift a))
  simpa [mul_comm (lift a)] using hh

end Q484.Criterion

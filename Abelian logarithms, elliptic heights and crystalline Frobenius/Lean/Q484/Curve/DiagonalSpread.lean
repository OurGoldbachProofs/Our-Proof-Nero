import Mathlib

namespace Q484.Curve
variable {A B : Type} [CommRing A] [CommRing B]

theorem diagonal_clear (S : Submonoid A) (I : Ideal A) (hfg : I.FG) (t : A)
    (h : ∀ x ∈ I, ∃ s : S, t ∣ s.val * x) :
    ∃ s : S, ∀ x ∈ I, t ∣ s.val * x := by
  classical
  obtain ⟨T,hT⟩ := hfg
  have hf (U : Finset A) (hu : ∀ x ∈ U, x ∈ I) : ∃ s : S, ∀ x ∈ U, t ∣ s.val * x := by
    induction U using Finset.induction_on with
    | empty => exact ⟨1,by simp⟩
    | @insert a U ha ih =>
      obtain ⟨s,hs⟩ := h a (hu a (Finset.mem_insert_self _ _))
      obtain ⟨r,hr⟩ := ih (fun x hx => hu x (Finset.mem_insert_of_mem hx))
      refine ⟨s*r,?_⟩
      intro x hx
      change t ∣ (s.val*r.val)*x
      rcases Finset.mem_insert.mp hx with rfl | hx
      · rw [mul_comm s.val, mul_assoc]
        exact dvd_mul_of_dvd_right hs _
      · rw [mul_assoc]
        exact dvd_mul_of_dvd_right (hr x hx) _
  obtain ⟨s,hs⟩ := hf T (fun x hx => by rw [← hT]; exact Submodule.subset_span hx)
  refine ⟨s,?_⟩
  intro x hx
  rw [← hT] at hx
  induction hx using Submodule.span_induction with
  | mem a ha => exact hs a ha
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add]; exact dvd_add ha hb
  | smul c a _ ha =>
    rw [smul_eq_mul,mul_left_comm]
    exact dvd_mul_of_dvd_right ha _

theorem diagonal_spread (S : Submonoid A) [Algebra A B] [IsLocalization S B]
    (I : Ideal A) (hfg : I.FG) (t : A)
    (h : I.map (algebraMap A B) ≤ Ideal.span {algebraMap A B t}) :
    ∃ s : S, ∀ x ∈ I, t ∣ s.val * x := by
  apply diagonal_clear S I hfg t
  intro x hx
  obtain ⟨y,hy⟩ := Ideal.mem_span_singleton.mp (h (Ideal.mem_map_of_mem _ hx))
  obtain ⟨⟨a,s⟩,ha⟩ := IsLocalization.surj S y
  have he : algebraMap A B (s.val*x) = algebraMap A B (t*a) := by
    rw [map_mul,map_mul,hy,mul_comm _ (algebraMap A B t * y),mul_assoc,ha]
  obtain ⟨r,hr⟩ := (IsLocalization.eq_iff_exists S B).mp he
  refine ⟨r*s, r.val*a, ?_⟩
  change r.val*s.val*x = t*(r.val*a)
  rw [mul_assoc,hr,mul_left_comm]


theorem diagonal_open (I : Ideal A) (s t : A) (f : A →+* B) (hu : IsUnit (f s))
    (h : ∀ x ∈ I, t ∣ s*x) : I.map f ≤ Ideal.span {f t} := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro x hx
  change f x ∈ Ideal.span {f t}
  obtain ⟨a,ha⟩ := h x hx
  obtain ⟨u,hu⟩ := hu
  apply Ideal.mem_span_singleton.mpr
  refine ⟨↑u⁻¹ * f a,?_⟩
  rw [mul_left_comm,← map_mul,← ha,map_mul,← hu,← mul_assoc,Units.inv_mul,one_mul]


theorem diagonal_spread_kernel (S : Submonoid A) [Algebra A B] [IsLocalization S B]
    {R : Type} [CommRing R] (d : A →+* R) (hfg : (RingHom.ker d).FG) (t : A)
    (h : (RingHom.ker d).map (algebraMap A B) ≤ Ideal.span {algebraMap A B t}) :
    ∃ s : S, ∀ {C : Type} [CommRing C] (f : A →+* C) [Algebra A C]
      [IsLocalization.Away s.val C], f = algebraMap A C →
      ∀ {T : Type} [CommRing T] (e : C →+* T) (j : R →+* T),
      Function.Injective j → e.comp f = j.comp d →
      RingHom.ker e ≤ Ideal.span {f t} := by
  obtain ⟨s,hs⟩ := diagonal_spread (B := B) S _ hfg t h
  refine ⟨s,?_⟩
  intro C _ f _ _ hf T _ e j hj he
  subst f
  have hu : IsUnit (algebraMap A C s.val) := IsLocalization.map_units C
    (⟨s.val,Submonoid.mem_powers _⟩ : Submonoid.powers s.val)
  apply le_trans _ (diagonal_open (RingHom.ker d) _ t (algebraMap A C) hu hs)
  intro x hx
  obtain ⟨⟨a,r⟩,ha⟩ := IsLocalization.surj (Submonoid.powers s.val) x
  have hd : d a = 0 := by
    apply hj
    change j.comp d a = j 0
    rw [← he,RingHom.comp_apply,← ha,map_mul,show e x = 0 from hx,zero_mul,map_zero]
  have hm := Ideal.mem_map_of_mem (algebraMap A C) (show a ∈ RingHom.ker d from hd)
  rw [← ha] at hm
  obtain ⟨u,hu⟩ := IsLocalization.map_units C r
  rw [← hu] at hm
  simpa [mul_assoc] using Ideal.mul_mem_right (↑u⁻¹ : C) _ hm

end Q484.Curve



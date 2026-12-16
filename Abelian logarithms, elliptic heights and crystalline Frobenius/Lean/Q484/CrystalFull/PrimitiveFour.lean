import Mathlib

namespace Q484.CrystalFull
open Polynomial IsLocalRing

variable {K : Type*} [Field K] (B : ValuationSubring K)

private theorem primitive_scale (s : Finset K) :
    (∀ x ∈ s, x = 0) ∨ ∃ t : K, t ≠ 0 ∧ (∀ x ∈ s, t * x ∈ B) ∧
      ∃ x ∈ s, t * x = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s _ ih =>
    rcases ih with h | ⟨t,ht,hb,y,hy,he⟩
    · by_cases hx : x = 0
      · left
        simpa only [Finset.forall_mem_insert] using And.intro hx h
      right
      refine ⟨x⁻¹,inv_ne_zero hx,?_,x,Finset.mem_insert_self _ _,inv_mul_cancel₀ hx⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · rw [inv_mul_cancel₀ hx]
        exact B.one_mem
      rw [h z hz,mul_zero]
      exact B.zero_mem
    right
    by_cases hx : t * x ∈ B
    · refine ⟨t,ht,?_,y,Finset.mem_insert_of_mem hy,he⟩
      simpa only [Finset.forall_mem_insert] using And.intro hx hb
    have hn : t * x ≠ 0 := fun e => hx (e.symm ▸ B.zero_mem)
    refine ⟨(t*x)⁻¹*t,mul_ne_zero (inv_ne_zero hn) ht,?_,x,
      Finset.mem_insert_self _ _,by rw [mul_assoc,inv_mul_cancel₀ hn]⟩
    intro z hz
    rw [mul_assoc]
    rcases Finset.mem_insert.mp hz with rfl | hz
    · rw [inv_mul_cancel₀ hn]
      exact B.one_mem
    exact B.toSubring.mul_mem ((B.mem_or_inv_mem _).resolve_left hx) (hb z hz)

private noncomputable def primitive_coeffs (P : Polynomial K) : Finset K := by
  classical
  exact P.support.image P.coeff

private theorem primitive_lift (t : K) (P : Polynomial K)
    (h : ∀ x ∈ primitive_coeffs P, t * x ∈ B) :
    ∃ p : Polynomial B, p.map B.toSubring.subtype = C t * P ∧
      ∀ x ∈ primitive_coeffs P, t * x = 1 → p.map (residue B) ≠ 0 := by
  classical
  have lift : C t * P ∈ Polynomial.lifts B.toSubring.subtype := by
    rw [lifts_iff_coeff_lifts]
    intro n
    rw [coeff_C_mul]
    refine ⟨⟨_,?_⟩,rfl⟩
    change t * P.coeff n ∈ B
    by_cases hn : P.coeff n = 0
    · rw [hn,mul_zero]
      exact B.zero_mem
    exact h _ (Finset.mem_image.mpr ⟨n,mem_support_iff.mpr hn,rfl⟩)
  obtain ⟨p,hp⟩ := lift
  refine ⟨p,hp,?_⟩
  intro x hx ex hz
  obtain ⟨n,_,rfl⟩ := Finset.mem_image.mp hx
  have hc := congrArg (fun q : Polynomial K => q.coeff n) hp
  change (p.map B.toSubring.subtype).coeff n = (C t * P).coeff n at hc
  rw [coeff_map,coeff_C_mul,ex] at hc
  have ho : p.coeff n = 1 := Subtype.ext hc
  have hr := congrArg (fun q : Polynomial (ResidueField B) => q.coeff n) hz
  change (p.map (residue B)).coeff n = (0 : Polynomial (ResidueField B)).coeff n at hr
  rw [coeff_map,ho,map_one,coeff_zero] at hr
  exact one_ne_zero hr

theorem primitive_four (A C D E : Polynomial K) (nz : D ≠ 0 ∨ E ≠ 0) :
    ∃ (t : K) (a c d e : Polynomial B), t ≠ 0 ∧
      a.map B.toSubring.subtype = Polynomial.C t * A ∧
      c.map B.toSubring.subtype = Polynomial.C t * C ∧
      d.map B.toSubring.subtype = Polynomial.C t * D ∧
      e.map B.toSubring.subtype = Polynomial.C t * E ∧
      (a.map (residue B) ≠ 0 ∨ c.map (residue B) ≠ 0 ∨
        d.map (residue B) ≠ 0 ∨ e.map (residue B) ≠ 0) := by
  classical
  let s := primitive_coeffs A ∪ (primitive_coeffs C ∪ (primitive_coeffs D ∪ primitive_coeffs E))
  have mem (x : K) : x ∈ s ↔ x ∈ primitive_coeffs A ∨ x ∈ primitive_coeffs C ∨
      x ∈ primitive_coeffs D ∨ x ∈ primitive_coeffs E := by simp only [s,Finset.mem_union]
  rcases primitive_scale B s with h | ⟨t,ht,hb,x,hx,he⟩
  · have vanish (P : Polynomial K) (sub : primitive_coeffs P ⊆ s) : P = 0 := by
      ext n
      rw [coeff_zero]
      by_contra hn
      exact hn (h _ (sub (Finset.mem_image.mpr ⟨n,mem_support_iff.mpr hn,rfl⟩)))
    rcases nz with hd | he
    · exact (hd (vanish D fun _ hu => (mem _).mpr (.inr (.inr (.inl hu))))).elim
    exact (he (vanish E fun _ hu => (mem _).mpr (.inr (.inr (.inr hu))))).elim
  obtain ⟨a,ha,ra⟩ := primitive_lift B t A fun z hz => hb z ((mem z).mpr (.inl hz))
  obtain ⟨c,hc,rc⟩ := primitive_lift B t C fun z hz => hb z ((mem z).mpr (.inr (.inl hz)))
  obtain ⟨d,hd,rd⟩ := primitive_lift B t D fun z hz => hb z ((mem z).mpr (.inr (.inr (.inl hz))))
  obtain ⟨e,hf,re⟩ := primitive_lift B t E fun z hz => hb z ((mem z).mpr (.inr (.inr (.inr hz))))
  refine ⟨t,a,c,d,e,ht,ha,hc,hd,hf,?_⟩
  rcases (mem x).mp hx with hu | hu | hu | hu
  · exact .inl (ra x hu he)
  · exact .inr (.inl (rc x hu he))
  · exact .inr (.inr (.inl (rd x hu he)))
  exact .inr (.inr (.inr (re x hu he)))

end Q484.CrystalFull



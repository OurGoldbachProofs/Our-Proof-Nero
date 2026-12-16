import Q484.Crystal.TraceTransportCompleteComp

namespace Q484.Crystal
universe u
variable {R S : Type u} [CommRing R] [CommRing S]

theorem trace_complete_frob_map_coeff {p q : ℕ} (f : R →+* S) {x y : R}
    (h : x-y^q ∈ Ideal.span {(p:R)}) : f x-(f y)^q ∈ Ideal.span {(p:S)} := by
  obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp h
  exact Ideal.mem_span_singleton.mpr ⟨f z,by rw [← map_pow,← map_sub,hz,map_mul,map_natCast]⟩

variable {p : ℕ} [Fact p.Prime]
private theorem trace_map_padic_unique {n : ℕ} (hn : (p:S)^n = 0)
    (a b : ℤ_[p] →+* S) : a = b := by
  apply RingHom.ext
  intro x
  obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec n x)
  have he (c : ℤ_[p] →+* S) : c x = (PadicInt.appr x n : S) := by
    apply sub_eq_zero.mp
    rw [← map_natCast c,← map_sub,hz,map_mul,map_pow,map_natCast,hn,zero_mul]
  exact (he a).trans (he b).symm

theorem trace_complete_frob_map_pd [Algebra ℤ_[p] R] [Algebra ℤ_[p] S]
    {n : ℕ} (hn : (p:S)^n = 0) (f : R →+* S) :
    (traceTransportPadicPD p R).IsDPMorphism (traceTransportPadicPD p S) f := by
  apply DividedPowers.IsDPMorphism.of_comp (PadicInt.dividedPowers p)
    (traceTransportPadicPD p R) (traceTransportPadicPD p S)
    (algebraMap ℤ_[p] R) f (trace_transport_p_ideal p R) (trace_transport_padic_compat p R)
  rw [trace_map_padic_unique hn (f.comp (algebraMap ℤ_[p] R)) (algebraMap ℤ_[p] S)]
  exact trace_transport_padic_compat p S

local notation "J" => Ideal.span {(p:R)}
local notation "K" => Ideal.span {(p:S)}

theorem trace_complete_quotient_map (p : ℕ) (f : R →+* S) (n : ℕ) :
    ∃ g : R ⧸ (Ideal.span {(p:R)})^(n+1) →+* S ⧸ (Ideal.span {(p:S)})^(n+1),
      g.comp (Ideal.Quotient.mk ((Ideal.span {(p:R)})^(n+1))) =
        (Ideal.Quotient.mk ((Ideal.span {(p:S)})^(n+1))).comp f := by
  let k := (Ideal.Quotient.mk ((Ideal.span {(p:S)})^(n+1))).comp f
  have hk : ∀ a ∈ (Ideal.span {(p:R)})^(n+1), k a = 0 := by
    intro a ha
    rw [Ideal.span_singleton_pow] at ha
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul,map_pow,map_natCast,trace_transport_matrix_nil S p n,zero_mul]
  exact ⟨Ideal.Quotient.lift _ k hk,RingHom.ext fun _ => rfl⟩

variable [Algebra ℤ_[p] R] [Algebra ℤ_[p] S] [IsAdicComplete (Ideal.span {(p:R)}) R] [IsAdicComplete (Ideal.span {(p:S)}) S]

set_option maxHeartbeats 8000000 in
theorem trace_complete_frob_map (A W : WeierstrassCurve.Affine R)
    [A.IsElliptic] [W.IsElliptic] (hu : ¬ IsUnit (p:R)) (r : ℕ)
    (h₁ : W.a₁-A.a₁^(p^r) ∈ J) (h₂ : W.a₂-A.a₂^(p^r) ∈ J)
    (h₃ : W.a₃-A.a₃^(p^r) ∈ J) (h₄ : W.a₄-A.a₄^(p^r) ∈ J)
    (h₆ : W.a₆-A.a₆^(p^r) ∈ J) (f : R →+* S) (hv : ¬ IsUnit (p:S)) :
    (traceCompleteFrob A W hu r h₁ h₂ h₃ h₄ h₆).map f =
      traceCompleteFrob (A.map f) (W.map f) hv r
        (trace_complete_frob_map_coeff f h₁) (trace_complete_frob_map_coeff f h₂)
        (trace_complete_frob_map_coeff f h₃) (trace_complete_frob_map_coeff f h₄)
        (trace_complete_frob_map_coeff f h₆) := by
  apply (trace_transport_complete_frob (A.map f) (W.map f) hv r
    (trace_complete_frob_map_coeff f h₁) (trace_complete_frob_map_coeff f h₂)
    (trace_complete_frob_map_coeff f h₃) (trace_complete_frob_map_coeff f h₄)
    (trace_complete_frob_map_coeff f h₆)).unique
  · intro n N Q
    obtain ⟨P⟩ := trace_transport_matrix_reduction A W hu r h₁ h₂ h₃ h₄ h₆ n
    obtain ⟨g,hg⟩ := trace_complete_quotient_map p f n
    have pd := trace_complete_frob_map_pd (trace_transport_matrix_nil S p n) g
    have he := TraceFrobAction.matrix_map_eq pd P Q
      (congrArg (fun b : R →+* S ⧸ K^(n+1) => A.map b) hg)
      (congrArg (fun b : R →+* S ⧸ K^(n+1) => W.map b) hg)
    rw [← he,← trace_complete_frob_reduce A W hu r h₁ h₂ h₃ h₄ h₆ n _ P]
    apply Matrix.ext
    intro i j
    exact (DFunLike.congr_fun hg (traceCompleteFrob A W hu r h₁ h₂ h₃ h₄ h₆ i j)).symm
  · exact trace_complete_frob_reduce (A.map f) (W.map f) hv r
      (trace_complete_frob_map_coeff f h₁) (trace_complete_frob_map_coeff f h₂)
      (trace_complete_frob_map_coeff f h₃) (trace_complete_frob_map_coeff f h₄)
      (trace_complete_frob_map_coeff f h₆)

end Q484.Crystal



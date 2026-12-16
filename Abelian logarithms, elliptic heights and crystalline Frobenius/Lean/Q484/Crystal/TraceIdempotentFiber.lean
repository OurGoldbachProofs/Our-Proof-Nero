import Mathlib

namespace Q484.Crystal
open PrimeSpectrum
variable {k R : Type*} [Field k] [CommRing R] [Algebra k R]
    (ε : R →ₐ[k] k)

theorem trace_idempotent_fiber_fg (fg : (RingHom.ker ε).FG)
    (hm : RingHom.ker ε = (RingHom.ker ε)^2) :
    ∃ e : R, IsIdempotentElem e ∧ ε e = 1 ∧ ∀ x : R, e*x = ε x • e := by
  have hi : IsIdempotentElem (RingHom.ker ε) := by
    change RingHom.ker ε * RingHom.ker ε = RingHom.ker ε
    simpa only [pow_two] using hm.symm
  obtain ⟨d,hd,he⟩ := (Ideal.isIdempotentElem_iff_of_fg _ fg).mp hi
  change RingHom.ker ε = Ideal.span {d} at he
  have hz : ε d = 0 := RingHom.mem_ker.mp (by
    rw [he]
    exact Ideal.subset_span (Set.mem_singleton _))
  change d*d = d at hd
  refine ⟨1-d,?_,by rw [map_sub,map_one,hz,sub_zero],?_⟩
  · change (1-d)*(1-d) = 1-d
    linear_combination hd
  · intro x
    have mem : x - algebraMap k R (ε x) ∈ RingHom.ker ε := by
      rw [RingHom.mem_ker,map_sub,ε.commutes]
      exact sub_self _
    rw [he,Ideal.mem_span_singleton] at mem
    obtain ⟨a,ha⟩ := mem
    rw [Algebra.smul_def]
    linear_combination (1-d) * ha - a * hd

theorem trace_idempotent_fiber [Module.Finite k R]
    (hm : RingHom.ker ε = (RingHom.ker ε)^2) :
    ∃ e : R, IsIdempotentElem e ∧ ε e = 1 ∧ ∀ x : R, e*x = ε x • e := by
  have : IsNoetherian R R := isNoetherian_of_tower k inferInstance
  exact trace_idempotent_fiber_fg ε (IsNoetherian.noetherian _) hm

theorem trace_idempotent_basicOpen {e : R} (he : ε e = 1)
    (act : ∀ x : R, e*x = ε x • e) :
    (basicOpen e : Set (PrimeSpectrum R)) =
      {⟨RingHom.ker ε,RingHom.ker_isPrime ε⟩} := by
  have hm := RingHom.ker_isMaximal_of_surjective ε
    (fun t => ⟨algebraMap k R t, ε.commutes t⟩)
  ext P
  rw [Set.mem_singleton_iff]
  change e ∉ P.asIdeal ↔ _
  constructor
  · intro h
    apply PrimeSpectrum.ext
    symm
    apply hm.eq_of_le P.isPrime.ne_top
    intro x hx
    have hz : e*x ∈ P.asIdeal := by
      rw [act,RingHom.mem_ker.mp hx,zero_smul]
      exact P.asIdeal.zero_mem
    exact (P.isPrime.mem_or_mem hz).resolve_left h
  · rintro rfl
    change e ∉ RingHom.ker ε
    rw [RingHom.mem_ker,he]
    exact one_ne_zero

theorem trace_idempotent_clopen [Module.Finite k R]
    (hm : RingHom.ker ε = (RingHom.ker ε)^2) :
    IsClopen ({⟨RingHom.ker ε,RingHom.ker_isPrime ε⟩} : Set (PrimeSpectrum R)) := by
  obtain ⟨e,_,he,act⟩ := trace_idempotent_fiber ε hm
  constructor
  · rw [isClosed_singleton_iff_isMaximal]
    exact RingHom.ker_isMaximal_of_surjective ε (fun t => ⟨algebraMap k R t, ε.commutes t⟩)
  · rw [← trace_idempotent_basicOpen ε he act]
    exact (basicOpen e).isOpen

end Q484.Crystal

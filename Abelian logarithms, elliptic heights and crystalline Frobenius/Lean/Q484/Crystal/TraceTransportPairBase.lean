import Q484.Crystal.TraceTransportGraphBase

namespace Q484.Crystal
open Polynomial
variable {R A A' : Type*} [CommRing R] [CommRing A] [CommRing A']
    [Algebra R A] [Algebra R A'] (N : ℕ) (f : A →ₐ[R] A')
local notation "T" => AdjoinRoot (X^N : A[X])
local notation "T'" => AdjoinRoot (X^N : A'[X])
local notation "ι" => algebraMap A T
local notation "ι'" => algebraMap A' T'
local notation "S" => AdjoinRoot.root (X^N : A[X])
local notation "S'" => AdjoinRoot.root (X^N : A'[X])

set_option maxHeartbeats 800000 in
theorem trace_transport_pair_base (x y a b : A) (F : T → T → Prop) (G : T' → T' → Prop)
    (hFG : ∀ v w, F v w → G (traceTruncBase N f v) (traceTruncBase N f w))
    (p : T × T) (q : T' × T')
    (hp : p.1 ∈ Ideal.span {S} ∧ p.2 ∈ Ideal.span {S} ∧ F (ι x+p.1) (ι y+p.2) ∧
      ι b*p.1-ι a*p.2 = S)
    (hq : q.1 ∈ Ideal.span {S'} ∧ q.2 ∈ Ideal.span {S'} ∧
      G (ι' (f x)+q.1) (ι' (f y)+q.2) ∧ ι' (f b)*q.1-ι' (f a)*q.2 = S')
    (huniq : ∃! z : T' × T', z.1 ∈ Ideal.span {S'} ∧ z.2 ∈ Ideal.span {S'} ∧
      G (ι' (f x)+z.1) (ι' (f y)+z.2) ∧ ι' (f b)*z.1-ι' (f a)*z.2 = S') :
    traceTruncBase N f (ι x+p.1) = ι' (f x)+q.1 ∧
    traceTruncBase N f (ι y+p.2) = ι' (f y)+q.2 := by
  have mem (v : T) (hv : v ∈ Ideal.span {S}) :
      traceTruncBase N f v ∈ Ideal.span {S'} := by
    obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp hv
    rw [map_mul, trace_trunc_base_x]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
  have e : (traceTruncBase N f p.1, traceTruncBase N f p.2) = q := by
    refine huniq.unique ⟨mem _ hp.1,mem _ hp.2.1,?_,?_⟩ hq
    · simpa only [map_add,trace_trunc_base_c] using hFG _ _ hp.2.2.1
    · simpa only [map_sub,map_mul,trace_trunc_base_c,trace_trunc_base_x] using
        congrArg (traceTruncBase N f) hp.2.2.2
  have ex : traceTruncBase N f p.1 = q.1 := congrArg Prod.fst e
  have ey : traceTruncBase N f p.2 = q.2 := congrArg Prod.snd e
  rw [map_add,map_add,trace_trunc_base_c,trace_trunc_base_c,ex,ey]
  exact ⟨rfl,rfl⟩

end Q484.Crystal

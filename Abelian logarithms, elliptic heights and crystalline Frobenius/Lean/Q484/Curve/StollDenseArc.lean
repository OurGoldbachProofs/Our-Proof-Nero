import Mathlib

namespace Q484.Curve
open Filter Topology
variable (k K : Type*) [Field k] [Countable k] [NontriviallyNormedField K]
    [CompleteSpace K] [Algebra k K]

theorem stollDenseArc : Dense {z : K | Transcendental k z} := by
  classical
  let R (p : Polynomial k) := {z : K | z ∈ p.aroots K}
  have hc : (⋃ p, R p).Countable := Set.countable_iUnion fun p =>
    (Multiset.finite_toSet (p.aroots K)).countable
  letI := hc.to_subtype
  have h : Dense (⋂ z : (⋃ p, R p), ({z.val} : Set K)ᶜ) :=
    dense_iInter_of_isOpen (fun _ => isOpen_compl_singleton) (fun z => dense_compl_singleton z.val)
  apply h.mono
  intro z hz
  rintro ⟨p,hp,he⟩
  have hmem : z ∈ ⋃ p, R p := Set.mem_iUnion.mpr ⟨p,Polynomial.mem_aroots.mpr ⟨hp,he⟩⟩
  exact Set.mem_iInter.mp hz ⟨z,hmem⟩ rfl

theorem stollDenseArcOpen (U : Set K) (hu : IsOpen U) :
    Dense {z : U | Transcendental k (z.val : K)} := by
  apply dense_iff_inter_open.mpr
  intro V hv hn
  obtain ⟨_,⟨z,hz,rfl⟩,ht⟩ := dense_iff_inter_open.mp (stollDenseArc k K)
    (Subtype.val '' V) (hu.isOpenMap_subtype_val V hv) (hn.image Subtype.val)
  exact ⟨z,hz,ht⟩

theorem stollDenseArcClosure (U : Set K) (hu : IsOpen U) :
    U ⊆ closure (U ∩ {z : K | Transcendental k z}) := by
  intro z hz
  rw [mem_closure_iff]
  intro V hv hV
  obtain ⟨w,⟨hw,hw'⟩,ht⟩ := dense_iff_inter_open.mp (stollDenseArc k K)
    (V ∩ U) (hv.inter hu) ⟨z,hV,hz⟩
  exact ⟨w,hw,hw',ht⟩

end Q484.Curve

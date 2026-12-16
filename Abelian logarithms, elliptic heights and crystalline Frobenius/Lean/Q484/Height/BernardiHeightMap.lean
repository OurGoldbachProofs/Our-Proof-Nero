import Q484.Height.BernardiUniqueGlobal
import Q484.Height.BernardiRegular
import Q484.Height.BernardiNeighborhood
import Q484.Height.BernardiCompact
import Q484.Signed.CommonMultiple

namespace Q484.Height
open Filter Topology

variable {G E F K : Type*} [AddCommGroup G] [AddCommGroup E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [CompactSpace E]
    [T2Space E] [TotallyDisconnectedSpace E]
    [Field F] [CharZero F] [Field K] [CharZero K]

theorem bernardi_normalized_map (j : F →+* K) (f : G →+ E) (b : G → F) (c : G → K)
    (near : ∀ᶠ A in comap f (𝓝 0), j (b A) = c A) {h : G → F}
    (hh : BernardiNormalized b h) : BernardiNormalized c (fun A => j (h A)) := by
  obtain ⟨U,hu,H⟩ := bernardi_neighborhood f near
  letI : (U.comap f).FiniteIndex := bernardi_comap_finiteIndex f U hu
  obtain ⟨n,hn,mem⟩ := Q484.Signed.common_local_multiple (A := fun _ : Unit => G)
    (fun _ => U.comap f)
  obtain ⟨q,m,hm,val⟩ := hh
  refine ⟨fun A B => ?_,m*n,Nat.mul_pos hm hn,fun A => ?_⟩
  · simpa only [map_add,map_mul,map_ofNat] using congrArg j (q A B)
  · have em : f ((m*n) • A) ∈ U := by
      rw [mul_smul,map_nsmul]
      exact U.nsmul_mem (show f (n • A) ∈ U from mem () A) m
    have he := val (n • A)
    rw [bernardi_quad_nsmul h q,← mul_smul] at he
    have e : b ((m*n) • A) = h A * ((m*n : ℕ) : F)^2 := by
      rw [Nat.cast_mul,mul_pow]
      rw [eq_div_iff (pow_ne_zero 2 (by exact_mod_cast hm.ne' : (m : F) ≠ 0))] at he
      rw [← he]
      ring
    rw [← H _ em,e,map_mul,map_pow,map_natCast,mul_div_cancel_right₀ _
      (pow_ne_zero 2 (by exact_mod_cast (Nat.mul_pos hm hn).ne' : ((m*n : ℕ) : K) ≠ 0))]

theorem bernardi_height_map (j : F →+* K) (L : F → F) (M : K → K)
    (hm : ∀ y, j (L y) = M (j y)) (x : G → ℚ) (s : G → F) (t : G → K)
    (A : G) (hs : A ≠ 0 → j (s A) = t A) :
    j (bernardiHeight L x s A) = bernardiHeight M x t A := by
  classical
  by_cases ha : A = 0
  · simp [bernardiHeight,ha]
  simp only [bernardiHeight,if_neg ha,map_mul,map_ofNat,hm,map_div₀,map_ratCast,hs ha]

end Q484.Height

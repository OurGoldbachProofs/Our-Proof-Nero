import Q484.Signed.CMReceivingFrame

namespace Q484.Signed
open Q484.Height Q484.HeightGrid Q484.Crystal
variable {I K : Type} [Field K] [LinearOrder I]

theorem cm_receiving_mem (g : Kˣ →* Multiplicative K) (S : K → K)
    (q chi s d : I → K) (D : PairIndex I → K) (b : K) (M : Subfield K)
    (logmem : ∀ x ∈ M, bernardiUpperLog g x ∈ M) (smem : ∀ x ∈ M, S x ∈ M)
    (hq : ∀ i, q i ∈ M) (hchi : ∀ i, chi i ∈ M) (hs : ∀ i, s i ∈ M)
    (hd : ∀ i, d i ∈ M) (hD : ∀ e, D e ∈ M) (hb : b ∈ M) :
    ∀ i, cmReceivingFrame g S q chi s d D b i ∈ M := by
  have ht (i : I) : chi i - 1 / s i ∈ M :=
    M.sub_mem (hchi i) (M.div_mem M.one_mem (hs i))
  rintro ((⟨i,k⟩|e)|i)
  · fin_cases k
    · exact hq i
    · exact ht i
  · exact M.add_mem (M.add_mem
      (logmem _ (M.div_mem
        (M.mul_mem (M.mul_mem (hD e) (smem _ (hq _))) (smem _ (hq _)))
        (M.mul_mem (M.mul_mem (hd _) (hd _)) (smem _ (M.add_mem (hq _) (hq _))))))
      (M.mul_mem (ht _) (hq _))) (M.mul_mem (M.mul_mem hb (hq _)) (hq _))
  · exact hchi i

end Q484.Signed

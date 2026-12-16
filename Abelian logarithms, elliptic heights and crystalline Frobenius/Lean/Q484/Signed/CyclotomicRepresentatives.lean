import Q484.Signed.CyclotomicLayerConj
import Q484.Signed.CyclotomicCocycle
import Q484.Signed.KummerTowerRestriction
import Q484.Signed.KummerLayerSurj
import Q484.Signed.KummerCocycles

namespace Q484.Signed

theorem cyclotomic_representatives (p : ℕ) {D : Type*} [Group D]
    [TopologicalSpace D] [CompactSpace D] [ContinuousMul D] [T2Space D]
    [TotallyDisconnectedSpace D] (tower : ℕ → Subgroup D) [∀ n, (tower n).Normal]
    (L : Type*) [AddCommGroup L] [DistribMulAction D L]
    [TopologicalSpace L] [DiscreteTopology L] [IsTopologicalAddGroup L] [ContinuousSMul D L]
    (hd : Antitone tower) (hc : ∀ i, IsClosed (tower i : Set D))
    {G E : Type*} [Group G] [TopologicalSpace G] [AddCommGroup E] [DistribMulAction G E]
    [TopologicalSpace E] [DiscreteTopology E] [IsTopologicalAddGroup E]
    (N : Subgroup G) [N.Normal] (res : D →* G) (inc : E →+ L)
    (hres : ∀ g : kummerInfinityGroup tower, res g.val ∈ N)
    (hcont : Continuous res) (equiv : ∀ g x, inc (res g • x) = g • inc x) :
    letI := galoisPrimaryAction p E G
    let loc := kummerTowerRestriction p tower L hd N res inc hres
    ∀ (γ : D) (b : N → galoisPrimary p E), b ∈ signedCocycles N (galoisPrimary p E) →
    ∃ (n : ℕ) (c : D → L), (fun g : tower n => c g.val) ∈ kummerLayerZ p tower L n ∧
      loc b = tateInc (kummerLayerUp p tower L hd) n (kummerLayerRepr p tower L n c) ∧
      loc (fun k => res γ • b (signedConj N (res γ) k)) =
        tateInc (kummerLayerUp p tower L hd) n
          (kummerLayerRepr p tower L n (fun g => γ • c (γ⁻¹ * g * γ))) := by
  intro loc γ b hb
  letI := galoisPrimaryAction p E G
  let r : kummerInfinityGroup tower →* N :=
    { toFun := fun g => ⟨res g.val,hres g⟩
      map_one' := Subtype.ext (map_one res)
      map_mul' := fun g k => Subtype.ext (map_mul res g.val k.val) }
  have cr : Continuous r := (hcont.comp continuous_subtype_val).subtype_mk hres
  let d := fun g => primaryPlaceMap p inc (b (r g))
  have cont : Continuous d :=
    (show Continuous (primaryPlaceMap p inc) from continuous_of_discreteTopology).comp (hb.1.comp cr)
  have cl : IsClosed ((⨅ i, tower i : Subgroup D) : Set D) := by
    have eq : ((⨅ i, tower i : Subgroup D) : Set D) = ⋂ i, (tower i : Set D) := by
      ext g
      simp only [SetLike.mem_coe,Subgroup.mem_iInf,Set.mem_iInter]
    rw [eq]
    exact isClosed_iInter hc
  obtain ⟨c,hc',he⟩ := kummerLayerExtension (⨅ i, tower i) cl
    (fun g => (d g).val) (continuous_subtype_val.comp cont)
  have ht (g : kummerInfinityGroup tower) : ∃ n : ℕ, p^n • c g.val = 0 := by
    rw [he g]
    exact (d g).property
  have hz (g k : kummerInfinityGroup tower) : c (g.val*k.val) = c g.val + g.val • c k.val := by
    change c (↑(g*k)) = _
    rw [he (g*k),he g,he k]
    change inc (b (r (g*k))).val = inc (b (r g)).val + g.val • inc (b (r k)).val
    rw [map_mul,hb.2]
    change inc ((b (r g)).val + res g.val • (b (r k)).val) = _
    rw [map_add,equiv]
  obtain ⟨n,hn⟩ := kummerLayerDescend p tower L hd hc c hc' ht hz
  refine ⟨n,c,hn,kummerLayerClass_repr p tower L hd hc n c hn d (fun g => (he g).symm),?_⟩
  have hconj : (fun g : tower n => γ • c (γ⁻¹ * g.val * γ)) ∈ kummerLayerZ p tower L n := by
    exact (cyclotomicLayerCochain p tower L γ n ⟨_,hn⟩).property
  refine kummerLayerClass_repr p tower L hd hc n _ hconj
    (fun g => primaryPlaceMap p inc (res γ • b (signedConj N (res γ) (r g)))) ?_
  intro g
  let k : kummerInfinityGroup tower := ⟨γ⁻¹ * g.val * γ, by
    rw [Subgroup.mem_iInf]
    intro i
    exact (signedConj (tower i) γ ⟨g.val,(iInf_le tower i : (⨅ j, tower j) ≤ tower i) g.property⟩).property⟩
  have eq : signedConj N (res γ) (r g) = r k := by
    apply Subtype.ext
    change (res γ)⁻¹ * res g.val * res γ = res (γ⁻¹ * g.val * γ)
    rw [map_mul,map_mul,map_inv]
  change inc (res γ • (b (signedConj N (res γ) (r g))).val) = γ • c k.val
  rw [eq,equiv,he k]
  rfl

end Q484.Signed

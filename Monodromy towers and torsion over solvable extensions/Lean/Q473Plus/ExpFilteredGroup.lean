import Q473Plus.ExpCostBlocks
import Q473Plus.FiltrationProduct
import Q473Plus.Surface.WeightedErrorGroup
import Q473Plus.Surface.WeightedErrorImage
namespace Q473Plus
open Exact.Words Surface Matrix NormedSpace
open scoped commutatorElement
variable {p n r : ℕ} [Fact p.Prime] {T : Type*}
    [NormedRing T] [NormedAlgebra ℚ_[p] T] [CompleteSpace T]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

theorem exp_filtered_group
    (ι : Matrix (Fin n) (Fin n) ℤ_[p] →+* T) (ci : Continuous ι) (inj : Function.Injective ι)
    (small : ∀ a, ι ((p : ℤ_[p])^2 • a) ∈ Metric.eball (0 : T) (expSeries ℚ_[p] T).radius)
    (external : uniformMatrixExponential p n ι) (hn : 3 ≤ n) (odd : Odd n)
    (cop : Nat.Coprime r n) (hr : 30*n ≤ r)
    (j : (Matrix (Fin n) (Fin n) ℤ_[p])ˣ →* G) (cj : Continuous j)
    (π : G →* (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℤ_[p])ˣ) (cp : Continuous π)
    (eq : ∀ x, (π (j x)).val = Matrix.fromBlocks x.val 0 0 (x⁻¹).val.transpose) :
    ∃ (U : Subgroup G) (f : Matrix (Fin n) (Fin n) ℤ_[p] → G), IsOpen (U : Set G) ∧
      (∀ h, ∀ Z ∈ weightSL (p : ℤ_[p]) n (r*2^h), ∃ M N,
        ι M = exp (ι Z) ∧ ι N = exp (ι (-Z.transpose)) ∧
        (π (f Z)).val = Matrix.fromBlocks M 0 0 N) ∧
      (∀ h, ∀ Z ∈ weightSL (p : ℤ_[p]) n (r*2^h),
        f Z ∈ closure (U.subtype '' (Subgroup.derivedSeries U h : Set U))) ∧
      (∀ h, ∀ x ∈ Subgroup.derivedSeries U h, ∃ Z ∈ weightSL (p : ℤ_[p]) n (r*2^h),
        (π x.val).val - (π (f Z)).val ∈ weightedError p n signedWeight (r*2^h+8*n)) := by
  obtain ⟨e,B,form,_,image,step,comm⟩ := weightUniformBlocks ι ci inj small external hn odd cop hr j cj
  let W := weightedErrorGroup π n signedWeight
  have single (h : ℕ) (b : G) (hb : b ∈ B h) :
      (π b).val - 1 ∈ weightedError p n signedWeight (r*2^h) := by
    obtain ⟨Z,hZ,rfl⟩ := (show b ∈ (j ∘ e) '' _ from (image h) ▸ (show b ∈ (B h : Set G) from hb))
    rw [Function.comp_apply,eq]
    exact exp_cost_blocks ι ci inj small (by omega)
      (le_trans (by omega : 2*n ≤ r) (Nat.le_mul_of_pos_right r (by positivity))) hZ _ _
      (form h Z hZ).1 (form h Z hZ).2
  have inc (h : ℕ) : B h ≤ W (r*2^h) := fun b hb => ⟨single h b hb,single h _ ((B h).inv_mem hb)⟩
  obtain ⟨U,sub,err,upper⟩ := filtration_product W (fun _ _ h => weightedErrorGroup_anti h)
    (weightedErrorGroup_comm π n signedWeight) B r (8*n) inc comm
  refine ⟨U,j ∘ e,?_,?_,?_,?_⟩
  · apply U.isOpen_of_mem_nhds (g := 1)
    exact Filter.mem_of_superset ((weightedErrorGroup_open π n signedWeight (r+8*n) cp).mem_nhds
      (W _).one_mem) err
  · exact fun h Z hz => ⟨_,_,(form h Z hz).1,(form h Z hz).2,eq _⟩
  · exact fun h Z hz => weightUniformInside B step U sub (j ∘ e) image id continuous_id h Z hz
  · intro h x hx
    obtain ⟨b,hb,z,hz,hxz⟩ := upper h x hx
    have hb' := single h b hb
    change b ∈ (B h : Set G) at hb
    rw [image] at hb
    obtain ⟨Z,hZ,rfl⟩ := hb
    refine ⟨Z,hZ,?_⟩
    rw [hxz,map_mul,Units.val_mul]
    have hm := weightedError_anti (Nat.le_add_left (r*2^h+8*n) (r*2^h))
      (weightedError_mul hb' hz.1)
    rw [sub_mul,mul_sub,one_mul,mul_one] at hm
    simpa only [sub_add_cancel] using (weightedError p n signedWeight (r*2^h+8*n)).add_mem hm hz.1
end Q473Plus


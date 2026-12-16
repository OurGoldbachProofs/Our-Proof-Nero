import Q484.Curve.FieldEndRepresentation
import Q484.Curve.PositivePoints
import Q484.Curve.StollSchemeGGK

namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj TensorProduct
attribute [local instance] fieldPointModule endTensorModule schemePointZariski pointZariski
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] [IsAlgClosed F] {m : ℕ}
  (A P : AbelianVariety F) (π : Fin m → (P.variety ⟶ A.variety)) [∀ i, IsMonHom (π i)]
  (h : IsLimit (Fan.mk (f := fun _ : Fin m => A.variety) P.variety π))
  (v : Fin m → A.points) (z : P.points) (hz : ∀ i, z.toMul ≫ π i = (v i).toMul)
  (hd : P.cyclicDense z)

include h hz hd in
theorem dense_integral_end_rows (u : Fin m → fieldEndRing A F)
    (hu : ∑ i, u i • v i = 0) : u = 0 := by
  classical
  choose f hf ef using fun i => fieldEnd_surjective A F (u i)
  have act (i : Fin m) (x : A.points) : u i • x = geomPointHom A A (f i) x := by
    rw [← ef i]
    apply A.extend_injective F
    refine (fieldPointStable A F (fieldEnd A F (f i)) x).choose_spec.trans ?_
    exact congrArg Additive.ofMul (Category.assoc (fieldPointArrow F F) x.toMul (f i))
  let q : P.points →+ A.points := ∑ i, (geomPointHom A A (f i)).comp (geomPointHom P A (π i))
  have eq (y : P.points) : q y = ∑ i, geomPointHom A A (f i) (geomPointHom P A (π i) y) := by
    simp [q]
  have zero : q z = 0 := by
    have e (i) : geomPointHom P A (π i) z = v i := congrArg Additive.ofMul (hz i)
    rw [eq]
    simp_rw [e,← act]
    exact hu
  let w : Additive (P.variety ⟶ A.variety) := ∑ i, Additive.ofMul (π i ≫ f i)
  have ew (y : P.points) : q y = Additive.ofMul (y.toMul ≫ w.toMul) := by
    let a : Additive (P.variety ⟶ A.variety) →+ A.points :=
      { toFun := fun t => Additive.ofMul (y.toMul ≫ t.toMul)
        map_zero' := congrArg Additive.ofMul (MonObj.comp_one y.toMul)
        map_add' := fun t r => congrArg Additive.ofMul (MonObj.comp_mul y.toMul t.toMul r.toMul) }
    change q y = a (∑ i, Additive.ofMul (π i ≫ f i))
    rw [eq,map_sum]
    exact Finset.sum_congr rfl fun i _ => congrArg Additive.ofMul (Category.assoc y.toMul (π i) (f i))
  have hc : Continuous q := by
    rw [show (⇑q) = fun y => Additive.ofMul (y.toMul ≫ w.toMul) from funext ew]
    exact pointZariski_continuous P.variety A.variety w.toMul
  letI := stoll_points_t1 A
  have cl : IsClosed (q.ker : Set P.points) := isClosed_singleton.preimage hc
  have all (y : P.points) : q y = 0 := by
    have sub : (AddSubgroup.zmultiples z : Set P.points) ⊆ (q.ker : Set P.points) := by
      intro a ha
      obtain ⟨b,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp ha
      exact AddMonoidHom.mem_ker.mpr (by rw [map_zsmul,zero,smul_zero])
    exact closure_minimal sub cl (hd y)
  funext i
  have fi : f i = 1 := by
    apply positive_points_ext A
    intro x
    let p : Fin m → A.points := Pi.single i x
    let y : P.points := Additive.ofMul (Fan.IsLimit.lift h (fun j => (p j).toMul))
    have ep (j) : geomPointHom P A (π j) y = p j :=
      congrArg Additive.ofMul (Fan.IsLimit.fac h (fun j => (p j).toMul) j)
    have e := all y
    rw [eq,Finset.sum_eq_single i] at e
    · rw [ep,show p i = x by simp [p]] at e
      rw [MonObj.comp_one]
      exact congrArg Additive.toMul e
    · intro j _ hj
      rw [ep,show p j = 0 by simp [p,hj],map_zero]
    · simp
  rw [← ef i]
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro x
  change Additive.ofMul (x.toMul ≫ f i) = 0
  rw [fi,MonObj.comp_one]
  rfl

include h hz hd in
theorem dense_rational_end_rows (u : Fin m → ℚ ⊗[ℤ] fieldEndRing A F)
    (hu : ∑ i, u i • rationalTensor A.points (v i) = 0) : u = 0 := by
  classical
  choose a ha b hb using fun i => rationalTensor_denominator (u i)
  let N := ∏ i, a i
  have hn : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => ha i
  choose c hc using fun i => Finset.dvd_prod_of_mem a (Finset.mem_univ i)
  let t := fun i => c i • b i
  have ht (i) : N • u i = rationalTensor (fieldEndRing A F) (t i) := by
    rw [show N = a i * c i from hc i,mul_comm,mul_smul,hb,← map_zsmul]
  have he : rationalTensor A.points (∑ i, t i • v i) = 0 := by
    rw [map_sum,← show N • (∑ i, u i • rationalTensor A.points (v i)) = 0 by rw [hu,smul_zero],
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => (endTensor_zsmul (u i) N (t i) (ht i) (v i)).symm
  obtain ⟨r,hr,er⟩ := (rationalTensor_eq_zero_iff _).mp he
  have ez : (fun i => r • t i) = 0 := by
    apply dense_integral_end_rows A P π h v z hz hd
    rw [Finset.smul_sum] at er
    simpa only [smul_assoc] using er
  funext i
  have e : (r * N) • u i = 0 := by
    rw [mul_smul,ht,← map_zsmul,show r • t i = 0 from congrFun ez i,map_zero]
  rw [← Int.cast_smul_eq_zsmul ℚ] at e
  have ne : ((r * N : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (mul_ne_zero hr hn)
  have hcancel := congrArg (fun w : ℚ ⊗[ℤ] fieldEndRing A F => ((r * N : ℤ) : ℚ)⁻¹ • w) e
  simp only [inv_smul_smul₀ ne, smul_zero] at hcancel
  exact hcancel

end Q484.Curve


import Q484.Rank.CounterSurface
import Q484.Rank.CounterRationalChart
import Q484.Rank.CounterGeometry
import Q484.Rank.CounterProduct
import Q484.Rank.CounterModel
import Q484.Geometry.GlobalCover

namespace Q484.Rank
open CategoryTheory CategoryTheory.Limits Q484.Geometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
local notation "Ω" => AlgebraicClosure ℚ

set_option maxHeartbeats 1400000 in
theorem counter_rational [DecidableEq Ω] (model : CounterModel) (nl : CounterNagellLutz) :
    let A := powerBaseObject model.E
    ∃ (B : AbelianVariety ℚ) (q : Fin 2 → (B.variety ⟶ model.E.variety)),
      (∀ i, IsMonHom (q i)) ∧
      Nonempty (IsLimit (Fan.mk (f := fun _ : Fin 2 => model.E.variety) B.variety q)) ∧
      Module.finrank ℚ (lieSpace B.variety B.origin) = 2 ∧
      ∃ π : Fin 2 → ((powerBaseObject B).variety ⟶ A.variety),
      (∀ i, π i = (Over.pullback (fieldSpecMap ℚ Ω)).map (q i)) ∧
      (∀ i, IsMonHom (π i)) ∧
      Nonempty (IsLimit (Fan.mk (f := fun _ : Fin 2 => A.variety) (powerBaseObject B).variety π)) ∧
      ∃ X : Fin 2 → (powerBaseObject B).points,
      (∀ a b : ℤ, a • X 0 + b • X 1 = 0 → a = 0 ∧ b = 0) ∧
      ∀ C₀ : model.E.parameters (Fin 1), model.E.goodParameters C₀ →
      ∃ C : A.parameters (Fin 1), A.goodParameters C ∧
      C = Q484.Spread.pullChart C₀ (Q484.TangentBase.baseProj model.E.variety Ω)
        model.rationalChart_origin ∧
      ∀ (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
        [CompleteSpace L] [Algebra Ω L] [NormedAlgebra ℚ_[p] L],
      ∃ log : A.points →+ (Fin 1 → L), A.normalizedLog p C log ∧
        let Y := Matrix.of fun i j => log (Additive.ofMul ((X j).toMul ≫ π i)) 0
        Y.rank = 1 ∧ structuralRank ℚ Y = 2 := by
  intro A
  obtain ⟨P,Q,hind,h⟩ := counter_geometry nl model.E model.c model.hi
  obtain ⟨B,q,hq,hlim,hdim,π,hbase,hπ,hl,X,hX,hM⟩ := counter_surface model.E model.dimension P Q
  refine ⟨B,q,hq,hlim,hdim,π,hbase,hπ,hl,X,?_,?_⟩
  · intro a b hab
    apply hind a b
    have hproj (i : Fin 2) : a • counterColumns P Q 0 i + b • counterColumns P Q 1 i = 0 := by
      let q := (powerBaseObject B).trivialExtension.pointMap A.trivialExtension (π i)
      have he (j : Fin 2) : q (X j) = counterColumns P Q j i := congrArg Additive.ofMul (hX i j)
      have hz := congrArg q hab
      rw [map_add, map_zsmul, map_zsmul, map_zero, he, he] at hz
      exact hz
    exact Prod.ext (hproj 0) (hproj 1)
  intro C₀ h₀
  obtain ⟨C,hC,heC⟩ := model.rationalChart C₀ h₀
  refine ⟨C,hC,heC,?_⟩
  intro p hp L hL hchar hc halg hnorm
  obtain ⟨log,hn,_⟩ := A.exists_unique_normalizedLog (L := L) p C hC
  refine ⟨log,hn,?_⟩
  intro Y
  let ℓ : A.points →+ L := (Pi.evalAddMonoidHom (fun _ : Fin 1 => L) 0).comp log
  have he : Y = counterMatrix (log P 0) (log Q 0) := hM L ℓ
  rw [he]
  obtain ⟨hr,hs,_⟩ := h p L C hC log hn
  exact ⟨hr,hs⟩

end
end Q484.Rank


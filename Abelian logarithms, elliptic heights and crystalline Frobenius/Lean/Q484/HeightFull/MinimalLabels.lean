import Q484.Height.ColumnField
import Q484.HeightFull.LabelPool
import Q484.HeightGrid.OrbitMinimalUnramified

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Height
open Q484.Geometry Q484.Readout Q484.Division Q484.Upper Q484.Crystal

variable {K L I A : Type} [Field K] [NumberField K] [Field L] [Algebra K L]
  [CharZero L] [IsAlgClosed L] [IsGalois K L] [LinearOrder I] [Fintype I] [AddCommGroup A]
  (G B : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]
  [LocallyOfFiniteType G.hom] [LocallyOfFiniteType B.hom]

abbrev MixedLabels (I : Type) [LinearOrder I] := (I × Bool) ⊕ PairIndex I

set_option maxHeartbeats 2200000 in
theorem minimal_label_field (N : ℕ) [NeZero N]
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (i : (PairIndex I → Additive Lˣ) →+ fieldRows G L) (p : fieldRows G L →+ (I → A))
    (hi : Function.Injective i) (hp : Function.Surjective p) (hex : ∀ y, p y = 0 ↔ ∃ z, i z = y)
    (div : Function.Surjective (fun a : A => N • a))
    (identify : fieldRows B L ≃+ A) (β : killedBy N A ≃+ ZMod N × ZMod N) :
    ∃ (q : fieldRows G L), N • q = restrictPoints G (fieldPointArrow K L) R ∧
    let F := columnMinimal K L G B N q
    ∃ (_fin : FiniteDimensional K F) (_normal : Normal K F),
      (∃ Q : schemePoints G (Over.mk (fieldSpecMap K F)),
        N • Q = restrictPoints G (fieldPointArrow K F) R ∧
        Function.Surjective (torsionProjection N (towerPoints K F L G)) ∧
        Function.Surjective (torsionProjection N (towerPoints K F L B))) ∧
      let b := Fintype.card (MixedLabels I) ^ 2 + Fintype.card (MixedLabels I) + 1 + (2^2+2+1)
      Module.finrank K F ≤ N ^ b ∧
      letI : NumberField F := towerNumberField K F
      ∀ S : Finset ℕ, (∀ l ∈ S, Nat.Prime l) → unramifiedOutside K F (S ∪ N.primeFactors) →
        (Module.finrank ℚ F : ℝ) + rootDiscr F ≤ divisionBoundConstant K S * (N:ℝ)^(b+1) := by
  classical
  obtain ⟨q,hq⟩ := column_division_exists N (NeZero.pos N) i p hp hex div
    (restrictPoints G (fieldPointArrow K L) R)
  obtain ⟨d,_,_⟩ := composite_mixed_torsion_basis N i p hi hp hex
    (splitTorus_divisible N (NeZero.pos N))
    (coordinateKilledBy N (PairIndex I) (rootBasis N L)) (coordinateKilledBy N I β)
  let coord : (MixedLabels I → ZMod N) →+ TorsionCoords I N :=
    { toFun := fun v => (fun a => (v (.inl (a,false)),v (.inl (a,true))),fun j => v (.inr j))
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let labG := ((killedBy N (fieldRows G L)).subtype.comp d.symm.toAddMonoidHom).comp coord
  let labB : (Bool → ZMod N) →+ fieldRows B L :=
    { toFun := fun v => identify.symm (β.symm (v false,v true)).val
      map_zero' := by simp
      map_add' := by
        intro u v
        change identify.symm (β.symm ((u false,u true) + (v false,v true))).val = _
        rw [map_add]
        exact map_add identify.symm _ _ }
  have ontoG (x : fieldRows G L) (hx : N • x = 0) : ∃ v, labG v = x := by
    let z : killedBy N (fieldRows G L) := ⟨x,hx⟩
    let v : MixedLabels I → ZMod N := Sum.elim
      (fun a => if a.2 then ((d z).1 a.1).2 else ((d z).1 a.1).1) (d z).2
    have hc : coord v = d z := rfl
    refine ⟨v,?_⟩
    change (d.symm (coord v)).val = x
    rw [hc,d.symm_apply_apply]
  have ontoB (x : fieldRows B L) (hx : N • x = 0) : ∃ v, labB v = x := by
    let z : killedBy N A := ⟨identify x,by change N • identify x = 0; rw [← map_nsmul,hx,map_zero]⟩
    refine ⟨fun t => if t then (β z).2 else (β z).1,?_⟩
    change identify.symm (β.symm (β z)).val = x
    rw [β.symm_apply_apply]
    exact identify.symm_apply_apply x
  have torsB (v : Bool → ZMod N) : N • labB v = 0 := by
    apply identify.injective
    rw [map_nsmul,map_zero]
    change N • identify (identify.symm (β.symm (v false,v true)).val) = 0
    rw [identify.apply_symm_apply]
    exact (β.symm _).property
  obtain ⟨fin,normal,degree⟩ := column_minimal_degree K L G B N q
    (fun σ => by rw [hq]; exact smul_extendPoints σ R) labG ontoG
    (fun v => (d.symm (coord v)).property) labB ontoB torsB
  refine ⟨q,hq,?_⟩
  intro F
  refine ⟨fin,normal,?_,?_⟩
  · obtain ⟨splitG,splitB⟩ := (column_minimal_isLeast K L G B N q).1
    obtain ⟨Q,hQ⟩ := splitG q rfl
    refine column_split_field K F L G B N R q hq ⟨Q,hQ⟩ ?_ (fun z => splitB z.val z.property)
    intro z
    obtain ⟨y,hy⟩ := splitG (z.val + q) (by rw [smul_add,show N • z.val = 0 from z.property,zero_add])
    exact ⟨y-Q,by rw [map_sub,hy,hQ,add_sub_cancel_right]⟩
  · intro b
    have hd : Module.finrank K F ≤ N ^ b := by simpa only [Fintype.card_bool,b] using degree
    refine ⟨hd,?_⟩
    letI : NumberField F := towerNumberField K F
    letI : IsGalois K F := towerGalois K F
    intro S hS hu
    exact orbit_division_cost K F S N b (NeZero.pos N) hd hS hu

end Q484.Height

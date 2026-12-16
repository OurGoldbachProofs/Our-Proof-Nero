import Q484.JointCrystal.CurveGraphLaw
import Q484.JointCrystal.CurveStandardMark
import Q484.JointCrystal.CurvePlaceOfMaximal

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Geometry Q484.AddGraph Q484.Local Q484.Readout Q484.AddSection Q484.Projection.ProjectiveChart
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

theorem curve_standard_frames
    {K L I : Type} [Field K] [NumberField K] [Field L] [Algebra K L] [Fintype I]
    (A : AbelianVariety K) (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = A.variety.hom)
    (D : ∀ a : Fin 3 → I, Standard A e a)
    (G : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G]
    (s : ∀ i : I, chartObj A e (fun _ => i) 0 ⟶ G)
    (p : G ⟶ A.variety) [IsMonHom p]
    (hs : ∀ i, s i ≫ p = chartMap A e (fun _ => i) 0)
    (proj : ∀ a, schemePoints G (D a).T →+ schemePoints A.variety (D a).T)
    (hproj : ∀ a z, proj a z = Additive.ofMul (z.toMul ≫ p))
    (inc : ∀ a, Additive (Γ((D a).T.left, ⊤)ˣ) →+ schemePoints G (D a).T)
    (hex : ∀ a, (proj a).ker ≤ (inc a).range)
    (incK : Additive Kˣ →+ fieldRows G K)
    (exactK : (mapFieldPoints (L := K) p).ker ≤ incK.range)
    (incL : Additive Lˣ →+ fieldRows G L)
    (natInc : ∀ t, towerPoints K K L G (incK t) = incL (curveUnitsHom (algebraMap K L) t))
    (incM : ∀ M : IntermediateField K L, Additive Mˣ →+ fieldRows G M)
    (natM : ∀ (M : IntermediateField K L) t, towerPoints K M L G (incM M t) = incL (curveUnitsHom (algebraMap M L) t))
    (natD : ∀ (M : IntermediateField K L) a (u : Over.mk (fieldSpecMap K M) ⟶ (D a).T)
      (g : Γ((D a).T.left, ⊤)ˣ), restrictPoints G u (inc a (Additive.ofMul g)) =
        incM M (Additive.ofMul (Units.map (ev u).toMonoidHom g)))
    (triv : ∀ i, ∃ (V : G.left.Opens) (z : Γ(G.left,V)),
      ∀ (u : Over.mk (fieldSpecMap K L) ⟶ chartObj A e (fun _ => i) 0) t,
        curveFrameSection V z (Additive.ofMul (u ≫ s i) + incL t) = (t.toMul : L))
    (m : fieldRows G K) :
    ∃ S : Finset ℕ, (∀ q ∈ S, Nat.Prime q) ∧
      ∀ q : ℕ, q.Prime → q ∉ S → ∀ v : Ideal (𝓞 K), v.IsMaximal →
        v.LiesOver (Ideal.span {(q : ℤ)}) →
        ∀ (M : IntermediateField K L) [NumberField M]
          (w : Ideal (𝓞 M)) [w.IsMaximal] [w.LiesOver v],
          let torus := incL.comp (curveUnitsHom
            ((algebraMap M L).comp (curveFrameInclusion w).toRingHom))
          ∃ lift : fieldRows A.variety M → fieldRows G L,
            (∀ a, mapFieldPoints p (lift a) = towerPoints K M L A.variety a) ∧
            (∀ a b, ∃ t, lift a + lift b = lift (a+b) + torus t) ∧
            (∃ a t, towerPoints K K L G m = lift a + torus t) ∧
            ∀ a, ∃ (V : G.left.Opens) (z : Γ(G.left,V)),
              ∀ t, curveFrameSection V z (lift a + incL t) = (t.toMul : L) := by
  classical
  have hsec : ∀ a r, proj a (Additive.ofMul ((D a).p r ≫ s (a r))) =
      Additive.ofMul ((D a).p r ≫ chartMap A e a r) := by
    intro a r
    rw [hproj]
    change Additive.ofMul (((D a).p r ≫ s (a r)) ≫ p) = _
    rw [Category.assoc,hs]
    rfl
  obtain ⟨S,hS,law⟩ := curve_graph_law A e he D G s proj inc hex hsec
  obtain ⟨T,hT,mark⟩ := curve_standard_mark A e s p hs incK exactK incL natInc m
  refine ⟨S ∪ T,fun q h => (Finset.mem_union.mp h).elim (hS q) (hT q),?_⟩
  intro q hq hn v hv hvq M nM w hw hwv torus
  obtain ⟨W,hW⟩ := curvePlaceOfMaximal w
  subst w
  obtain ⟨pivot,mem,hadd⟩ := law q hq (fun h => hn (Finset.mem_union_left _ h)) v hv hvq M W
  let l : fieldRows A.variety M → fieldRows G M := fun a =>
    Additive.ofMul (chartPull (ambientEval _ a.toMul (mem a.toMul)) ≫ s (pivot a.toMul))
  refine ⟨fun a => towerPoints K M L G (l a),?_,?_,?_,?_⟩
  · intro a
    change Additive.ofMul ((towerArrow K M L ≫ chartPull (ambientEval _ a.toMul (mem a.toMul)) ≫
      s (pivot a.toMul)) ≫ p) = Additive.ofMul (towerArrow K M L ≫ a.toMul)
    rw [Category.assoc,Category.assoc,hs]
    have h := pointValues_chart A e (fun _ => pivot a.toMul) (fun _ => a.toMul)
      (fun _ => mem a.toMul) 0
    exact congrArg (fun z => Additive.ofMul (towerArrow K M L ≫ z)) h
  · intro a b
    obtain ⟨u,hu⟩ := hadd (incM M) (natD M) ![a.toMul,b.toMul,(a+b).toMul] rfl
    refine ⟨Additive.ofMul u,?_⟩
    change l a + l b = l (a+b) + incM M
      (Additive.ofMul (Units.map (curveFrameInclusion W.asIdeal).toMonoidHom u)) at hu
    rw [← map_add,hu,map_add,natM]
    rfl
  · let a := towerPoints K K M A.variety (mapFieldPoints p m)
    exact ⟨a,mark q hq (fun h => hn (Finset.mem_union_right _ h)) v hv hvq M W.asIdeal
      (pivot a.toMul) (mem a.toMul)⟩
  · intro a
    obtain ⟨V,z,hz⟩ := triv (pivot a.toMul)
    refine ⟨V,z,?_⟩
    intro t
    have h := hz (towerArrow K M L ≫ chartPull (ambientEval _ a.toMul (mem a.toMul))) t
    rw [Category.assoc] at h
    exact h

end Q484.JointCrystal

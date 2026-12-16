import Q484.Main.GridSelection
import Q484.PositiveSection.ZeroArch

open CategoryTheory AlgebraicGeometry NumberField Finset
open scoped CategoryTheory.MonObj Classical Fin.CommRing
namespace Q484.PositiveSection
open Q484.Geometry Q484.Readout Q484.Division Q484.Main
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

theorem zeroArchSelection {K F : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F]
    {A : AbelianVariety K} {E : VectorExtension A} {n N : ℕ} [NeZero N]
    {base : fieldSource K ⟶ E.total} {J : Type} [Fintype J]
    {C : RegularChart E.total base J}
    {Q : fieldRows E.total F} {label : (Fin n → ZMod N) →+ fieldRows E.total F}
    {place : Ideal (𝓞 K)} [place.IsMaximal] {p : ℕ} [Fact p.Prime]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    {g s c e₀ height Cinc : ℕ} {H G : ℝ}
    (h : gridSelection (E := E) C Q label place p g s c e₀ height Cinc H G) :
    gridSelection (E := E) C 0 label place p g s c e₀ height Cinc H G := by
  obtain ⟨q,accept,arch,hq,hc,hi,hp,ht,ha,hw,hh,hr,ho⟩ := h
  obtain ⟨arch₀,hw₀,hh₀⟩ := zeroArch C Q label arch hw hh
  have he (x : FullGrid (Fin n) N) (a : Option (Fin n) → Fin n → ZMod N) :
      (0,x.2) + gridTorsionEmbed (Fin n) N a =
        (0,(x + gridTorsionEmbed (Fin n) N a).2) := by
    apply Prod.ext
    · change (0 : Fin N) + 0 = 0
      exact zero_add _
    · rfl
  have hb (x : FullGrid (Fin n) N) : gridBlock Q label (0,x.2) = gridBlock 0 label x := by
    funext j
    cases j <;> simp [gridBlock]
  refine ⟨q,fun w x => accept w (0,x.2),arch₀,hq,hc,hi,hp,ht,?_,hw₀,hh₀,?_,?_⟩
  · intro w x
    simpa only [he x] using ha w (0,x.2)
  · intro w x hx
    simpa only [chartKeep, hb x] using hr w (0,x.2) hx
  intro T inst dec
  obtain ⟨loci,hl,hf⟩ := ho (T := T)
  refine ⟨loci,hl,?_⟩
  intro f hfi hinj
  obtain ⟨b,cost,hb₀,hcost,hpos,hs,hv⟩ := hf f hfi hinj
  refine ⟨b,cost,hb₀,hcost,hpos,hs,?_⟩
  intro v hn x j S hS
  obtain ⟨i,hi,hgood⟩ := hv v hn (0,x.2) j S hS
  refine ⟨i,hi,?_⟩
  simpa only [he x, chartKeep, hb (x + gridTorsionEmbed (Fin n) N (f i))] using hgood

end Q484.PositiveSection
#print axioms Q484.PositiveSection.zeroArchSelection

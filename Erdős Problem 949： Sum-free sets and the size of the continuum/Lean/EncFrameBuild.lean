import EncFrameDomain
import EncFrameDef
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open E949.Restriction.Padding
open scoped FirstOrder
namespace E949.Enc
noncomputable section
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
variable {α : Type} [LinearOrder α] [OrderBot α]

theorem encodeFrame {K O V : M} {ord : α → M} {rat : ℚ → M} {X : Frame α}
    (bound : ∀ i, ord i ∈ₘ O) (lab : X.coord → M) (inj : Function.Injective lab)
    (inside : ∀ i, lab i ∈ₘ K) (S : M) (sub : S ⊆ₘ V)
    (spec : ∀ v : M, v ∈ₘ S ↔ ∃ x ∈ X.spectrum, members v = Graph lab rat x) :
    ∃ a : M, a ∈ₘ FrameDomain K O V ∧ fSpec a = S ∧
      ∃ r : FrameRep ord rat a X, r.lab = lab := by
  obtain ⟨E,hfin,hE⟩ := finite_realize (Set.finite_range lab)
  have rep : ∀ x, x ∈ₘ E ↔ ∃ i, lab i = x := Set.ext_iff.mp hE
  have e : E ∈ₘ finSubM K := by
    refine mem_finSubM.mpr ⟨?_,hfin⟩
    intro x hx
    obtain ⟨i,rfl⟩ := (rep x).mp hx
    exact inside i
  obtain ⟨h,hh,val⟩ := finite_function lab (fun i => ord (X.ht i)) inj rep
    (fun _ => bound _)
  let g : X.coord × X.coord → M := fun p => opairM (lab p.1) (lab p.2)
  have gi : Function.Injective g := by
    intro p q he
    have eq := opairM_inj he
    exact Prod.ext (inj eq.1) (inj eq.2)
  have rg : ∀ x, x ∈ₘ (E ×ₘ E) ↔ ∃ i, g i = x := by
    intro x
    constructor
    · intro hx
      obtain ⟨u,hu,v,hv,rfl⟩ := mem_prodM.mp hx
      obtain ⟨i,rfl⟩ := (rep _).mp hu
      obtain ⟨j,rfl⟩ := (rep _).mp hv
      exact ⟨(i,j),rfl⟩
    · rintro ⟨i,rfl⟩
      exact opairM_mem_prodM.mpr ⟨(rep _).mpr ⟨i.1,rfl⟩,(rep _).mpr ⟨i.2,rfl⟩⟩
  obtain ⟨r,hr,pval⟩ := finite_function g (fun p => ord (X.pair p.1 p.2)) gi rg
    (fun _ => bound _)
  let tris := {p : (X.coord × X.coord) × X.coord | p.2 ∈ X.closure p.1.1 p.1.2}
  let code := fun p : (X.coord × X.coord) × X.coord => opairM (g p.1) (lab p.2)
  obtain ⟨f,_,hf⟩ := finite_realize (tris.toFinite.image code)
  have fs : f ⊆ₘ ((E ×ₘ E) ×ₘ E) := by
    intro x hx
    obtain ⟨p,_,rfl⟩ := (Set.ext_iff.mp hf x).mp hx
    exact opairM_mem_prodM.mpr ⟨(rg _).mpr ⟨p.1,rfl⟩,(rep _).mpr ⟨p.2,rfl⟩⟩
  have fc : ∀ i j k, opairM (opairM (lab i) (lab j)) (lab k) ∈ₘ f ↔
      k ∈ X.closure i j := by
    intro i j k
    rw [show (opairM (opairM (lab i) (lab j)) (lab k) ∈ₘ f) ↔ code ((i,j),k) ∈ code '' tris
      from Set.ext_iff.mp hf _]
    constructor
    · rintro ⟨p,hp,he⟩
      have eq := opairM_inj he
      have hp' : p = ((i,j),k) := Prod.ext (gi eq.1) (inj eq.2)
      subst p; exact hp
    · exact fun hx => ⟨_,hx,rfl⟩
  refine ⟨packFrame E h r f S,mem_frameDomain.mpr ⟨E,h,r,f,S,rfl,e,hh,hr,fs,sub⟩,
    fSpec_pack ..,⟨lab,inj,?_,?_,?_,?_,?_⟩,rfl⟩
  · simpa only [fCoord_pack] using rep
  · intro i; simpa only [fHt,fHeight_pack] using val i
  · intro i j; simpa only [fPair,fRank_pack] using pval (i,j)
  · simpa only [fCl,fClose_pack] using fc
  · simpa only [fSpec_pack] using spec
#print axioms encodeFrame
end
end E949.Enc

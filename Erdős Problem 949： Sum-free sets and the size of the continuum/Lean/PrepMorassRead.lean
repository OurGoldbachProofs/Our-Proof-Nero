import PrepMorassCompat
import PrepProduct
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing E949.Enc
open scoped FirstOrder
namespace E949.Prep.Code
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]

def readEdge (H i j c : M) :=
  ∃ t, t ∈ₘ H ∧ ¬ fstM t = emptyM M ∧ edge (edgeCode (fstM t)) i j c

theorem read_def (H : M) : Def3 M (readEdge H) := by
  apply curry₃
  unfold readEdge edge
  apply ex_def
  have x := defFn1_fstM (M := M)
  have y := defFn1_sndM (M := M)
  have a := (x.comp x).comp x
  have b := (x.comp x).comp y
  have c := x.comp y
  exact (Def1.comp_fn y (Def1.mem_const H)).and
    ((Def1.comp_fn (y.comp x) (Def1.eq_const (emptyM M))).not.and
      (comp₂ Def2.mem ((a.comp2 b defFn2_opairM).comp2 c defFn2_opairM) ((y.comp x).comp defEdge)))

open scoped Classical in
noncomputable def value (H i j : M) : M :=
  if h : ∃ c, readEdge H i j c then Classical.choose h else emptyM M

theorem value_def (H : M) (unique : ∀ i j c d, readEdge H i j c → readEdge H i j d → c = d) :
    DefFn2 M (value H) := by
  have hd := (read_def H).or ((Def3.of_def2_01 (Def2.ex_of_def3 (read_def H))).not.and
    (Def3.of_def1_2 (Def1.eq_const (emptyM M))))
  apply hd.iff_of_equiv
  intro i j c
  change _ ↔ value H i j = c
  unfold value
  split
  · next h =>
      exact ⟨fun u => unique _ _ _ _ (Classical.choose_spec h) (u.resolve_right (fun a => a.1 h)),
        by rintro rfl; exact .inl (Classical.choose_spec h)⟩
  · next h =>
      exact ⟨fun u => (u.resolve_left (fun a => h ⟨_,a⟩)).2.symm,fun e => .inr ⟨h,e.symm⟩⟩

theorem same_edge {κ : M} {G : Set M} (h : IsGenericFilter (poset κ) G)
    {p q i j c d : M} (hp : p ∈ G) (hq : q ∈ G) (vp : Valid κ p) (vq : Valid κ q)
    (a : edge (edgeCode p) i j c) (b : edge (edgeCode q) i j d) : c = d := by
  obtain ⟨r,hr,rp,rq⟩ := h.compat hp hq
  obtain ⟨nr,s⟩ := (ple_poset.mp rp).2.resolve_left vp.ne_empty
  have t := ((ple_poset.mp rq).2.resolve_left vq.ne_empty).2
  have vr := (mem_poset.mp (h.sub_P _ hr)).resolve_left nr
  have hf := vr.2.2.2.1
  exact (appM_eq_of_mem hf (s.2.2.2.2.1 _ a)).symm.trans (appM_eq_of_mem hf (t.2.2.2.2.1 _ b))

variable (κ : M) (Q : ForcingPoset M) {G : Set M} (hG : IsGenericFilter (prodPoset (poset κ) Q) G)
local notation "ℙ" => prodPoset (poset κ) Q
local notation "ι" => embedG ℙ hG
local notation "H" => mkExt ℙ hG (Subtype.mk (Gdot ℙ) (isPName_Gdot ℙ))

theorem read_iff (i j c : ForcingExt ℙ hG) :
    readEdge H i j c ↔ ∃ p ∈ projLeftG G, Valid κ p ∧ ∃ x y : M, ∃ d : Level M,
      x ≠ y ∧ edge (edgeCode p) x y d.val ∧ i = ι x ∧ j = ι y ∧ c = ι d.val := by
  constructor
  · rintro ⟨t,ht,ne,ed⟩
    obtain ⟨w,hw,rfl⟩ := (mem_Gdot_iff ℙ hG _).mp ht
    obtain ⟨p,hp,q,_,rfl⟩ := mem_prodM.mp (hG.sub_P _ hw)
    rw [embedG_opairM,fstM_opairM] at ne ed
    have vp := (mem_poset.mp hp).resolve_left (fun e => ne (e ▸ embedG_emptyM ℙ hG))
    have ep : edgeCode (ι p) = ι (edgeCode p) := by
      conv_lhs => rw [vp.normal]
      conv_rhs => rw [vp.normal]
      simp only [pack,edgeCode,embedG_opairM,sndM_opairM]
    unfold edge at ed
    rw [ep] at ed
    obtain ⟨z,hz,eq⟩ := (mem_embedG_iff ℙ hG _ _).mp ed
    obtain ⟨x,y,d,_,_,xy,rfl⟩ := vp.edge_mem hz
    rw [embedG_opairM,embedG_opairM] at eq
    obtain ⟨ij,ec⟩ := opairM_inj eq
    obtain ⟨ei,ej⟩ := opairM_inj ij
    exact ⟨p,⟨q,hw⟩,vp,x,y,d,xy,hz,ei,ej,ec⟩
  · rintro ⟨p,⟨q,hw⟩,vp,x,y,d,_,he,rfl,rfl,rfl⟩
    refine ⟨ι (opairM p q),(mem_Gdot_iff ℙ hG _).mpr ⟨_,hw,rfl⟩,?_⟩
    rw [embedG_opairM,fstM_opairM]
    have ep : edgeCode (ι p) = ι (edgeCode p) := by
      conv_lhs => rw [vp.normal]
      conv_rhs => rw [vp.normal]
      simp only [pack,edgeCode,embedG_opairM,sndM_opairM]
    refine ⟨fun e => vp.ne_empty ((embedG_inj ℙ hG).mp (e.trans (embedG_emptyM ℙ hG).symm)),?_⟩
    unfold edge
    rw [ep,← embedG_opairM,← embedG_opairM]
    exact (embedG_mem_iff ℙ hG).mpr he
#print axioms read_iff
end E949.Prep.Code

import EncSyntaxBuild

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder
namespace E949.Enc
open E949.Iso E949.Syntax949
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
    {D : M} {add : M → M → M} (had : DefFn2 M add) (atlas : Atlas D add)
    (wf : WellFounded (L_ZFC.Mem (M := M)))

include atlas wf in
theorem encode_generated {n : ℕ} (A : Presentation M (Space n))
    (mem : A.U ∈ₘ D) (eq : A.add = add)
    {S : Set (Space n)} (hs : Generated S) :
    ∃ T : M, GeneratedM add had D A.U T ∧ T ⊆ₘ A.U ∧ decode A T = S := by
  obtain ⟨k,t,rfl⟩ := hs
  induction k generalizing n with
  | zero =>
    change Finset (Space n) ⊕ Unit at t
    rcases t with s | _
    · obtain ⟨T,ht,he⟩ := finite_realize (s.finite_toSet.image A.e)
      have sub : T ⊆ₘ A.U := by
        intro z hz
        obtain ⟨x,_,rfl⟩ := (Set.ext_iff.mp he z).mp hz
        exact A.mem x
      refine ⟨T,generated_base mem sub (Or.inl ht),sub,?_⟩
      change decode A T = (s : Set (Space n))
      ext x
      change A.e x ∈ members T ↔ x ∈ (s : Set (Space n))
      rw [he]
      constructor
      · rintro ⟨y,hy,he⟩
        exact A.inj he ▸ hy
      · exact fun hx => ⟨x,hx,rfl⟩
    · refine ⟨A.U,generated_base mem (subM_refl _) (Or.inr rfl),subM_refl _,?_⟩
      change decode A A.U = Set.univ
      exact Set.eq_univ_of_forall A.mem
  | succ k ih =>
    change Term k n ⊕ (Term k n × Term k n) ⊕ (Term k n × Term k n) ⊕
      Term k n ⊕ (Σ m, Term k m × Aff m n) ⊕ (Σ m, Term k m × Aff n m) at t
    rcases t with s | ⟨s,t⟩ | ⟨s,t⟩ | s | ⟨m,s,a⟩ | ⟨m,s,a⟩
    · exact ih A mem eq s
    · obtain ⟨T,ht,st,et⟩ := ih A mem eq s
      obtain ⟨U,hu,su,eu⟩ := ih A mem eq t
      have sub : (T ∪ₘ U) ⊆ₘ A.U := fun z hz => (mem_unionM.mp hz).elim (st z) (su z)
      refine ⟨_,generated_binary mem ht hu sub (Or.inl rfl),sub,?_⟩
      change decode A (T ∪ₘ U) = eval k n s ∪ eval k n t
      rw [← et,← eu]
      exact Set.ext fun _ => mem_unionM
    · obtain ⟨T,ht,st,et⟩ := ih A mem eq s
      obtain ⟨U,hu,su,eu⟩ := ih A mem eq t
      have sub : (T ∩ₘ U) ⊆ₘ A.U := fun z hz => st z (mem_interM.mp hz).1
      refine ⟨_,generated_binary mem ht hu sub (Or.inr rfl),sub,?_⟩
      change decode A (T ∩ₘ U) = eval k n s ∩ eval k n t
      rw [← et,← eu]
      exact Set.ext fun _ => mem_interM
    · obtain ⟨T,ht,_,et⟩ := ih A mem eq s
      refine ⟨_,generated_hull mem ht,dyHullM_sub _ _ _ _,?_⟩
      change decode A (dyHullM A.U add had T) = dyHull (eval k n s)
      rw [← et]
      subst add
      exact Set.ext fun x => mem_dyHullM_iff wf A T x
    · obtain ⟨B,hB,eB⟩ := atlas.dimension m
      obtain ⟨T,ht,st,et⟩ := ih B hB eB s
      obtain ⟨f,hf,ef⟩ := encode_affine B A wf a
      have sub := affineImageM_sub B A hf.1 st
      rw [eB,eq] at hf
      refine ⟨_,generated_image mem ht hf sub,sub,?_⟩
      change decode A (affineImageM f T) = affine a '' eval k m s
      rw [decode_image B A ef st,et]
    · obtain ⟨B,hB,eB⟩ := atlas.dimension m
      obtain ⟨T,ht,_,et⟩ := ih B hB eB s
      obtain ⟨f,hf,ef⟩ := encode_affine A B wf a
      rw [eq,eB] at hf
      refine ⟨_,generated_preimage mem ht hf,affinePreimageM_sub _ _ _,?_⟩
      change decode A (affinePreimageM (opairM A.U f) T) = affine a ⁻¹' eval k m s
      rw [decode_preimage A B ef,et]

#print axioms encode_generated
end E949.Enc

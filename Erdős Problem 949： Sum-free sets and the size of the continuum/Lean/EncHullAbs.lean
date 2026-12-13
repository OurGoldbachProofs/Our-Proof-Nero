import EncHull
import EncClosureInd
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder
namespace E949.Enc
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC] {ι : Type}

theorem hull_point {D : Set (ι → ℚ)} {x : ι → ℚ} (hx : x ∈ D) : x ∈ dyHull D := by
  have h : x ∈ dyHull (insert x D) := dyHull_mix.mpr ⟨1,Mix.point⟩
  rwa [Set.insert_eq_of_mem hx] at h

theorem hull_witness {D : Set (ι → ℚ)} {x : ι → ℚ} (hx : x ∈ dyHull D) : D.Nonempty := by
  obtain ⟨n,J,inst,w,v,hw,hv,_⟩ := hx
  letI : Fintype J := inst
  by_contra h
  haveI : IsEmpty J := ⟨fun j => h ⟨v j,hv j⟩⟩
  exact (pow_ne_zero n (by decide : (2:ℕ) ≠ 0)) (hw.symm.trans (by simp))

theorem hull_mid {D : Set (ι → ℚ)} {x y : ι → ℚ}
    (hx : x ∈ dyHull D) (hy : y ∈ dyHull D) : mid x y ∈ dyHull D := by
  obtain ⟨p,hp⟩ := hull_witness hx
  have eq := Set.insert_eq_of_mem hp
  exact eq ▸ dyHull_mid (show x ∈ dyHull (insert p D) by rwa [eq])
    (show y ∈ dyHull (insert p D) by rwa [eq])

theorem hull_ind {D : Set (ι → ℚ)} {x : ι → ℚ} {P : (ι → ℚ) → Prop}
    (points : ∀ u ∈ D, P u) (step : ∀ u v, P u → P v → P (mid u v))
    (hx : x ∈ dyHull D) : P x := by
  obtain ⟨p,hp⟩ := hull_witness hx
  obtain ⟨a,ha⟩ := dyHull_mix.mp (show x ∈ dyHull (insert p D) by
    rwa [Set.insert_eq_of_mem hp])
  clear hx
  induction ha with
  | point => exact points p hp
  | offset hu => exact points _ hu
  | pair _ _ ih ij => exact step _ _ ih ij

theorem double_mid (x y : ι → ℚ) : mid x y + mid x y = x+y := by
  funext i
  simp only [Pi.add_apply,mid]
  ring

theorem internal_hull_least (V : M) (add : M → M → M) (had : DefFn2 M add)
    (S x : M) (hx : x ∈ₘ dyHullM V add had S) :
    Least V (fun F y => y ∈ₘ S ∨ midpointStep add F y) x := by
  have h := (mem_dyHullM _ _ _ _ _).mp hx
  refine ⟨h.1,fun A _ closed => h.2 A ?_⟩
  rintro y hy (hs|⟨a,b,ha,hb,he⟩)
  · exact closed (emptyM M)
      (mem_finSubM.mpr ⟨fun z hz => (notMem_emptyM z hz).elim,isFiniteM_empty⟩) y hy (Or.inl hs)
  · let F := insertM a (insertM b (emptyM M))
    have hf : F ⊆ₘ A := by
      intro z hz
      rcases mem_insertM.mp hz with rfl|h'
      · exact ha
      rcases mem_insertM.mp h' with rfl|h''
      · exact hb
      exact (notMem_emptyM z h'').elim
    exact closed F (mem_finSubM.mpr ⟨hf,isFiniteM_insert (isFiniteM_insert isFiniteM_empty)⟩)
      y hy (Or.inr ⟨a,b,mem_insertM.mpr (Or.inl rfl),
        mem_insertM.mpr (Or.inr (mem_insertM.mpr (Or.inl rfl))),he⟩)

theorem mem_dyHullM_iff (wf : WellFounded (L_ZFC.Mem (M := M)))
    (A : Iso.Presentation M (ι → ℚ)) (S : M) (x : ι → ℚ) :
    A.e x ∈ₘ dyHullM A.U A.add A.definable S ↔ x ∈ dyHull {u | A.e u ∈ₘ S} := by
  constructor
  · intro hx
    have least := internal_hull_least _ _ _ _ _ hx
    have rule : Def2 M (fun F y => y ∈ₘ S ∨ midpointStep A.add F y) :=
      (Def2.of_def1_right (Def1.mem_const S)).or (def2_midpointStep A.add A.definable)
    let P := fun y => ∀ v : ι → ℚ, A.e v = y → v ∈ dyHull {u | A.e u ∈ₘ S}
    suffices P (A.e x) from this x rfl
    refine least_ind wf rule (P := P) ?_ least
    rintro F _ sub ih y _ h v rfl
    rcases h with hs|⟨a,b,ha,hb,he⟩
    · exact hull_point hs
    obtain ⟨u,rfl⟩ := (A.rep _).mp (sub _ ha)
    obtain ⟨w,rfl⟩ := (A.rep _).mp (sub _ hb)
    rw [A.law,A.law] at he
    have eq : mid u w = v := by
      funext i
      have h' := congrFun (A.inj he) i
      simp only [Pi.add_apply] at h'
      unfold mid
      linarith
    rw [← eq]
    exact hull_mid (ih _ ha u rfl) (ih _ hb w rfl)
  · intro hx
    refine (mem_dyHullM _ _ _ _ _).mpr ⟨A.mem x,fun B hb => ?_⟩
    refine hull_ind (P := fun u => A.e u ∈ₘ B) (fun u hu => hb _ (A.mem u) (Or.inl hu)) ?_ hx
    intro u v hu hv
    apply hb _ (A.mem _)
    right
    exact ⟨A.e u,A.e v,hu,hv,by rw [A.law,A.law,double_mid]⟩

theorem members_dyHullM (wf : WellFounded (L_ZFC.Mem (M := M)))
    (A : Iso.Presentation M (ι → ℚ)) (S : M) (D : Set (ι → ℚ))
    (hs : ∀ x, A.e x ∈ₘ S ↔ x ∈ D) :
    members (dyHullM A.U A.add A.definable S) = A.e '' dyHull D := by
  have he : {u | A.e u ∈ₘ S} = D := Set.ext hs
  ext y
  constructor
  · intro hy
    obtain ⟨x,rfl⟩ := (A.rep _).mp (dyHullM_sub _ _ _ _ y hy)
    exact ⟨x,he ▸ (mem_dyHullM_iff wf A S x).mp hy,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    apply (mem_dyHullM_iff wf A S x).mpr
    rwa [he]

#print axioms mem_dyHullM_iff
#print axioms members_dyHullM
end E949.Enc

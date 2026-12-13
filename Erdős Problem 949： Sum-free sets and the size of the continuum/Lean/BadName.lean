import Generic949
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
    (ℙ : ForcingPoset M) {G : Set M} (hG : IsGenericFilter ℙ G)

include hG in
theorem avoid_below {D : M → Prop} (defD : Def1 M D)
    (avoid : ∀ p ∈ G, ¬ D p) : ∃ p ∈ G, ∀ q : M, ple ℙ q p → ¬ D q := by
  have hd := defD.or (Def1.not (Def1.ex_of_def2
    ((def2_ple ℙ).swap.and (Def2.of_def1_right defD))))
  have dense : IsDenseM ℙ (sepM ℙ.P hd) := by
    refine ⟨sepM_sub hd,fun p hp => ?_⟩
    by_cases h : ∃ q, ple ℙ q p ∧ D q
    · obtain ⟨q,hq,hD⟩ := h
      exact ⟨q,(mem_sepM hd).mpr ⟨ple_mem_left ℙ hq,Or.inl hD⟩,hq⟩
    · exact ⟨p,(mem_sepM hd).mpr ⟨hp,Or.inr h⟩,ple_refl ℙ hp⟩
  obtain ⟨p,hp,he⟩ := hG.generic _ dense
  exact ⟨p,hp,fun q hq hD => (((mem_sepM hd).mp he).2.resolve_left (avoid p hp)) ⟨q,hq,hD⟩⟩

def chosen (τ : PName ℙ) (p x : M) := ForcesMem ℙ p (checkM ℙ x) τ.val

theorem defChosen (τ : PName ℙ) : Def2 M (chosen ℙ τ) := by
  have h := Def2.ex_of_def3 ((Def3.of_def2_12 (defFn1_checkM ℙ)).and
    (Def3.of_def2_02 (Def2.of_def3_third τ.val (def3_forcesMem ℙ))))
  exact h.iff_of_equiv fun x y => by simp [chosen]

def violation (τ : PName ℙ) (V s : M) (add : M → M → M) (p : M) :=
  ∃ x y : M, x ∈ₘ V ∧ y ∈ₘ V ∧ chosen ℙ τ p x ∧ chosen ℙ τ p y ∧
    add x y ∈ₘ (s ⬝ₘ p)

theorem defViolation (τ : PName ℙ) (V s : M) {add : M → M → M}
    (ha : DefFn2 M add) : Def1 M (violation ℙ τ V s add) := by
  have hmem : Def2 M (fun p z => z ∈ₘ (s ⬝ₘ p)) := by
    have h := Def2.ex_of_def3 ((Def3.of_def2_02 (DefFn2.fix_left defFn2_appM s)).and
      (Def3.of_def2_12 Def2.mem))
    exact h.iff_of_equiv fun p z => by simp
  have h4 : Definable M (fun a : Fin 4 → M => add (a 1) (a 2) = a 3 ∧ a 3 ∈ₘ (s ⬝ₘ a 0)) :=
    (Definable.iff_of_equiv (fun a => by simp)
      (Definable.reindex (g := (![1,2,3] : Fin 3 → Fin 4)) ha)).and
    (Definable.iff_of_equiv (fun a => by simp)
      (Definable.reindex (g := (![0,3] : Fin 2 → Fin 4)) hmem))
  have hm : Def3 M (fun p x y => add x y ∈ₘ (s ⬝ₘ p)) := by
    exact (Definable.ex h4).iff_of_equiv fun a => by simp [Fin.snoc]; rfl
  exact Def1.ex_of_def2 (Def2.ex_of_def3 ((Def3.of_def1_1 (Def1.mem_const V)).and
    ((Def3.of_def1_2 (Def1.mem_const V)).and ((Def3.of_def2_01 (defChosen ℙ τ)).and
      ((Def3.of_def2_02 (defChosen ℙ τ)).and hm)))))

include hG in
theorem bad_name {s Y : M} (hs : IsFuncM s ℙ.P Y) (τ : PName ℙ) (V : M)
    {add : M → M → M} (ha : DefFn2 M add)
    (bad : ∀ x y : M, embedG ℙ hG x ∈ₘ mkExt ℙ hG τ → embedG ℙ hG y ∈ₘ mkExt ℙ hG τ →
      ¬ embedG ℙ hG (add x y) ∈ₘ genericSpectrum ℙ hG s) :
    ∃ p ∈ G, ∀ q : M, ple ℙ q p → ¬ violation ℙ τ V s add q := by
  apply avoid_below ℙ hG (defViolation ℙ τ V s ha)
  rintro p hp ⟨x,y,_,_,hx,hy,hxy⟩
  exact bad x y ⟨p,hp,hx⟩ ⟨p,hp,hy⟩
    ((mem_genericSpectrum ℙ hG hs _).mpr ⟨p,hp,_,hxy,rfl⟩)

#print axioms bad_name

theorem candidates (τ : PName ℙ) (V p : M) (hp : p ∈ G)
    (sub : ∀ z : ForcingExt ℙ hG, z ∈ₘ mkExt ℙ hG τ → z ∈ₘ embedG ℙ hG V) :
    ∃ E : M, (∀ x : M, x ∈ₘ E ↔ x ∈ₘ V ∧ ∃ q, ple ℙ q p ∧ chosen ℙ τ q x) ∧
      (∀ z : ForcingExt ℙ hG, z ∈ₘ mkExt ℙ hG τ → z ∈ₘ embedG ℙ hG E) := by
  have hd := Def1.ex_of_def2 ((Def2.of_def1_right (Def1.of_def2_right p (def2_ple ℙ))).and
    (defChosen ℙ τ).swap)
  refine ⟨sepM V hd,fun _ => mem_sepM hd,?_⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := (mem_embedG_iff ℙ hG _ _).mp (sub z hz)
  obtain ⟨q,hq,hforce⟩ := (mkExt_mem_iff ℙ hG ⟨checkM ℙ x,isPName_checkM ℙ x⟩ τ).mp hz
  obtain ⟨r,_,rp,rq⟩ := hG.compat hp hq
  exact (embedG_mem_iff ℙ hG).mpr ((mem_sepM hd).mpr ⟨hx,r,rp,forcesMem_le ℙ rq hforce⟩)

#print axioms candidates
end E949

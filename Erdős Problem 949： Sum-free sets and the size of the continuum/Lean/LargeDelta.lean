/-
Portions adapted from Chucheng Xiang, Erdos1127/Cohen/DeltaSystem.lean.
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
The generalization replaces the ω₁ argument with internal regularity and
maximal independent families. The indexed form permits repeated supports.
-/
import LargeDeltaCard
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Constructible Erdos1127.Cohen Erdos1127.Forcing
open scoped FirstOrder
namespace E949.LargeDelta
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC] {κ : M}

private theorem disjoint_subfamily (reg : IsRegularCardM κ) (unc : omegaM M ∈ₘ κ)
    {G : M} (big : CardLeM κ G)
    (fin : ∀ X, X ∈ₘ G → IsFiniteM X)
    (ne : ∀ X, X ∈ₘ G → ∃ y, y ∈ₘ X)
    (thin : ∀ x : M, ¬ CardLeM κ (sepM G (Def1.const_mem x))) :
    ∃ B, B ⊆ₘ G ∧ CardLeM κ B ∧
      ∀ a b : M, a ∈ₘ B → b ∈ₘ B → a ≠ b → (a ∩ₘ b) = emptyM M := by
  let D := fun a b : M => a ≠ b ∧ ∃ z, z ∈ₘ a ∧ z ∈ₘ b
  have defD : Def2 M D :=
    Def2.eq.not.and (Def2.ex_of_def3 ((Def3.of_def2_02 Def2.mem.swap).and
      (Def3.of_def2_12 Def2.mem.swap)))
  obtain ⟨B,sub,free,maximal⟩ := CH.greedy_internal G D defD
    (fun _ _ _ _ h => by
      obtain ⟨h, z, ha,hb⟩ := h
      exact ⟨Ne.symm h,z,hb,ha⟩)
    (fun _ _ h => h.1 rfl)
  refine ⟨B,sub,?_,?_⟩
  · by_contra small
    have few := small_union reg unc small (fun X hX bad =>
      not_cardLeM_of_ord_lt reg.1.1 unc (cardLeM_trans bad (cardLeM_omega_of_isFiniteM (fin X (sub _ hX)))))
    have hf : DefFn1 M (fun x => sepM G (Def1.const_mem x)) := CH.fiber_def G Def2.mem
    have cover : ∀ X, X ∈ₘ G → ∃ z, z ∈ₘ sUnionM B ∧ X ∈ₘ sepM G (Def1.const_mem z) := by
      intro X hX
      by_cases h : X ∈ₘ B
      · obtain ⟨z,hz⟩ := ne X hX
        exact ⟨z,mem_sUnionM.mpr ⟨X,h,hz⟩,(mem_sepM _).mpr ⟨hX,hz⟩⟩
      · obtain ⟨Y,hy,_,z,hz,hzy⟩ := maximal X hX h
        exact ⟨z,mem_sUnionM.mpr ⟨Y,hy,hzy⟩,(mem_sepM _).mpr ⟨hX,hz⟩⟩
    obtain ⟨z,_,hz⟩ := large_class reg unc big few hf cover
    exact thin z hz
  · intro a b ha hb hn
    apply extM
    intro z
    refine ⟨fun hz => ?_,fun hz => (notMem_emptyM z hz).elim⟩
    exact (free a ha b hb ⟨hn,z,mem_interM.mp hz⟩).elim
/-- Helper: `IsDeltaSystemM B r` (`∀ a b ∈ B, a ≠ b → a ∩ b = r`) is definable (`Def2`). -/
private lemma def2_isDeltaSystemM :
    Def2 M (fun B r => ∀ a b : M, a ∈ₘ B → b ∈ₘ B → a ≠ b → (a ∩ₘ b) = r) := by
  have hmemA : Definable M (k := 4) (fun xs => xs 2 ∈ₘ xs 0) :=
    Definable.reindex (g := (![2, 0] : Fin 2 → Fin 4)) Def2.mem
  have hmemB : Definable M (k := 4) (fun xs => xs 3 ∈ₘ xs 0) :=
    Definable.reindex (g := (![3, 0] : Fin 2 → Fin 4)) Def2.mem
  have hneq : Definable M (k := 4) (fun xs => xs 2 ≠ xs 3) :=
    (Definable.reindex (g := (![2, 3] : Fin 2 → Fin 4)) Def2.eq).not
  have hinter : Definable M (k := 4) (fun xs => (xs 2 ∩ₘ xs 3) = xs 1) :=
    Definable.reindex (g := (![2, 3, 1] : Fin 3 → Fin 4)) (defFn2_interM (M := M))
  have h4 : Definable M (k := 4)
      (fun xs => xs 2 ∈ₘ xs 0 → xs 3 ∈ₘ xs 0 → xs 2 ≠ xs 3 → (xs 2 ∩ₘ xs 3) = xs 1) :=
    hmemA.imp (hmemB.imp (hneq.imp hinter))
  have h3 : Definable M (k := 3)
      (fun xs => ∀ b : M, xs 2 ∈ₘ xs 0 → b ∈ₘ xs 0 → xs 2 ≠ b → (xs 2 ∩ₘ b) = xs 1) :=
    (Definable.all h4).iff_of_equiv fun xs => by
      constructor
      · intro h b; exact h b
      · intro h b; exact h b
  have h2 : Definable M (k := 2)
      (fun xs => ∀ a b : M, a ∈ₘ xs 0 → b ∈ₘ xs 0 → a ≠ b → (a ∩ₘ b) = xs 1) :=
    (Definable.all h3).iff_of_equiv fun xs => by
      constructor
      · intro h a b; exact h a b
      · intro h a b; exact h a b
  exact h2

/-- Helper: `Def1` for `{s ∈ F | cardM s = k}` as a function of `k`. -/
private lemma defFn1_cardFiber (F : M) :
    DefFn1 M (fun k => sepM F (defFn1_cardM.eq_fn (DefFn1.const k))) := by
  have h3 : Def3 M (fun k y s => s ∈ₘ y ↔ s ∈ₘ F ∧ cardM s = k) :=
    (Def3.of_def2_12 Def2.mem.swap).iff
      ((Def3.of_def1_2 (Def1.mem_const F)).and (Def3.of_def2_02 (defFn1_cardM (M := M)).swap))
  have h2 : Def2 M (fun k y => ∀ s : M, s ∈ₘ y ↔ s ∈ₘ F ∧ cardM s = k) := Def2.all_of_def3 h3
  exact h2.iff_of_equiv fun k y => by
    constructor
    · intro hy; apply extM; intro s
      rw [mem_sepM (defFn1_cardM.eq_fn (DefFn1.const k))]
      exact (hy s).symm
    · intro hy s; subst hy
      exact mem_sepM (defFn1_cardM.eq_fn (DefFn1.const k))
/-- Internal finite Δ-system lemma at every uncountable regular cardinal. -/
theorem unindexed (reg : IsRegularCardM κ) (unc : omegaM M ∈ₘ κ)
    {F : M} (hF_unc : CardLeM κ F)
    (hF_fin : ∀ s : M, s ∈ₘ F → IsFiniteM s) :
    ∃ B r : M, B ⊆ₘ F ∧ CardLeM κ B ∧
      ∀ a b : M, a ∈ₘ B → b ∈ₘ B → a ≠ b → (a ∩ₘ b) = r := by
  set ω := omegaM M
  have hex_const : ∃ n : M, n ∈ₘ ω ∧
      CardLeM κ (sepM F (defFn1_cardM.eq_fn (DefFn1.const n))) := by
    refine large_class reg unc hF_unc (not_cardLeM_of_ord_lt reg.1.1 unc)
      (defFn1_cardFiber F) ?_
    intro s hs
    exact ⟨cardM s,isFiniteM_iff_cardM_mem_omegaM.mp (hF_fin s hs),(mem_sepM _).mpr ⟨hs,rfl⟩⟩
  obtain ⟨n₀, hn₀, hFn₀_unc⟩ := hex_const
  -- Step 2: Prove by `omegaM_ind` on `n ∈ₘ ω` for families of constant size `n`!
  have hP_def : Def1 M (fun n => ∀ G : M, CardLeM κ G → (∀ s : M, s ∈ₘ G → cardM s = n) →
      ∃ B r : M, B ⊆ₘ G ∧ CardLeM κ B ∧
        ∀ a b : M, a ∈ₘ B → b ∈ₘ B → a ≠ b → (a ∩ₘ b) = r) := by
    have hconst : Def2 M (fun n G => ∀ s : M, s ∈ₘ G → cardM s = n) :=
      Def2.all_of_def3 ((Def3.of_def2_12 Def2.mem.swap).imp
        (Def3.of_def2_02 (defFn1_cardM (M := M)).swap))
    have hbody3 : Def3 M (fun G B r => B ⊆ₘ G ∧ CardLeM κ B ∧
        ∀ a b : M, a ∈ₘ B → b ∈ₘ B → a ≠ b → (a ∩ₘ b) = r) :=
      (Def3.of_def2_01 def2_subM.swap).and
        ((Def3.of_def1_1 (Def1.of_def2_left κ def2_cardLeM)).and (Def3.of_def2_12 def2_isDeltaSystemM))
    have hexBr1 : Def1 M (fun G => ∃ B r : M, B ⊆ₘ G ∧ CardLeM κ B ∧
        ∀ a b : M, a ∈ₘ B → b ∈ₘ B → a ≠ b → (a ∩ₘ b) = r) :=
      Def1.ex_of_def2 (Def2.ex_of_def3 hbody3)
    exact Def1.all_of_def2 ((Def2.of_def1_right (Def1.of_def2_left κ def2_cardLeM)).imp
      (hconst.imp (Def2.of_def1_right hexBr1)))
  have hind : ∀ n : M, n ∈ₘ ω → ∀ G : M, CardLeM κ G → (∀ s : M, s ∈ₘ G → cardM s = n) →
      ∃ B r : M, B ⊆ₘ G ∧ CardLeM κ B ∧
        ∀ a b : M, a ∈ₘ B → b ∈ₘ B → a ≠ b → (a ∩ₘ b) = r := by
    refine omegaM_ind hP_def ?_ (fun n hn ih G hG_unc hG_size => ?_)
    · intro G hG_unc hG_size
      exfalso
      have hG_sub : G ⊆ₘ singM (emptyM M) := fun s hs => by
        rw [mem_singM]
        obtain ⟨f, hbij⟩ := cardM_cardEq s
        rw [hG_size s hs] at hbij
        apply extM; intro z
        refine ⟨fun hzs => ?_, fun hz => (notMem_emptyM z hz).elim⟩
        obtain ⟨a, ha, _⟩ := hbij.2 z hzs
        exact (notMem_emptyM a ha).elim
      have hsing_eq : singM (emptyM M) = insertM (emptyM M) (emptyM M) :=
        extM fun z => by
          rw [mem_singM, mem_insertM]
          exact ⟨Or.inl, fun h => h.elim id fun h0 => (notMem_emptyM z h0).elim⟩
      have hG_cnt : CardLeM G ω :=
        cardLeM_omega_of_isFiniteM (isFiniteM_of_subM (hsing_eq ▸ hG_sub) (isFiniteM_insert isFiniteM_empty))
      exact not_cardLeM_of_ord_lt reg.1.1 unc (cardLeM_trans hG_unc hG_cnt)
    · by_cases hcase : ∃ x : M, CardLeM κ (sepM G (Def1.const_mem x))
      · -- Case A: some `x` belongs to at least κ many sets in `G`!
        obtain ⟨x, hx_unc⟩ := hcase
        set Gx := sepM G (Def1.const_mem x)
        have hdiff_def : DefFn1 M (fun s => s \ₘ singM x) := DefFn2.fix_right defFn2_sdiffM (singM x)
        let G' := imageM Gx hdiff_def
        have hG'_unc : CardLeM κ G' := by
          have hmaps : ∀ s : M, s ∈ₘ Gx → (s \ₘ singM x) ∈ₘ G' := fun s hs =>
            (mem_imageM hdiff_def).mpr ⟨s, hs, rfl⟩
          let φ := mkFuncM Gx hdiff_def
          have hφ_inj : IsInjM φ Gx G' := ⟨isFuncM_mkFuncM hdiff_def hmaps, fun a ha b hb hab => by
            rw [appM_mkFuncM hdiff_def hmaps ha, appM_mkFuncM hdiff_def hmaps hb] at hab
            have hxa : x ∈ₘ a := ((mem_sepM (Def1.const_mem x)).mp ha).2
            have hxb : x ∈ₘ b := ((mem_sepM (Def1.const_mem x)).mp hb).2
            apply extM; intro z
            by_cases hzx : z = x
            · subst hzx; exact ⟨fun _ => hxb, fun _ => hxa⟩
            · have hz1 : z ∈ₘ (a \ₘ singM x) ↔ z ∈ₘ a := by
                rw [mem_sdiffM, mem_singM]; exact ⟨fun h => h.1, fun h => ⟨h, hzx⟩⟩
              have hz2 : z ∈ₘ (b \ₘ singM x) ↔ z ∈ₘ b := by
                rw [mem_sdiffM, mem_singM]; exact ⟨fun h => h.1, fun h => ⟨h, hzx⟩⟩
              rw [← hz1, ← hz2, hab]⟩
          exact cardLeM_trans hx_unc ⟨φ, hφ_inj⟩
        have hG'_size : ∀ t : M, t ∈ₘ G' → cardM t = n := fun t ht => by
          rcases (mem_imageM hdiff_def).mp ht with ⟨s, hs, rfl⟩
          rcases (mem_sepM (Def1.const_mem x)).mp hs with ⟨hsG, hxs⟩
          exact cardM_sdiff_singM hn (hG_size s hsG) hxs
        obtain ⟨B', r', hB'_sub, hB'_unc, hB'_ds⟩ := ih G' hG'_unc hG'_size
        have hins_def : DefFn1 M (fun t => insertM x t) := DefFn2.fix_left defFn2_insertM x
        let B := imageM B' hins_def
        let r := insertM x r'
        have hB_sub : B ⊆ₘ G := fun a ha => by
          rcases (mem_imageM hins_def).mp ha with ⟨t, htB', rfl⟩
          rcases (mem_imageM hdiff_def).mp (hB'_sub t htB') with ⟨s, hsGx, rfl⟩
          rcases (mem_sepM (Def1.const_mem x)).mp hsGx with ⟨hsG, hxs⟩
          have hEq : insertM x (s \ₘ singM x) = s := extM fun z => by
            rw [mem_insertM, mem_sdiffM, mem_singM]
            exact ⟨fun h => by rcases h with rfl | ⟨hz, _⟩; exact hxs; exact hz,
              fun hz => by by_cases hzx : z = x; exact Or.inl hzx; exact Or.inr ⟨hz, hzx⟩⟩
          rwa [hEq]
        have hB_unc : CardLeM κ B := by
          have hmaps : ∀ t : M, t ∈ₘ B' → insertM x t ∈ₘ B := fun t ht =>
            (mem_imageM hins_def).mpr ⟨t, ht, rfl⟩
          let ψ := mkFuncM B' hins_def
          have hψ_inj : IsInjM ψ B' B := ⟨isFuncM_mkFuncM hins_def hmaps, fun t₁ ht₁ t₂ ht₂ hEq => by
            rw [appM_mkFuncM hins_def hmaps ht₁, appM_mkFuncM hins_def hmaps ht₂] at hEq
            have hx1 : ¬ (x ∈ₘ t₁) := by
              rcases (mem_imageM hdiff_def).mp (hB'_sub t₁ ht₁) with ⟨s, _, rfl⟩
              intro hx1; exact (mem_sdiffM.mp hx1).2 (mem_singM.mpr rfl)
            have hx2 : ¬ (x ∈ₘ t₂) := by
              rcases (mem_imageM hdiff_def).mp (hB'_sub t₂ ht₂) with ⟨s, _, rfl⟩
              intro hx2; exact (mem_sdiffM.mp hx2).2 (mem_singM.mpr rfl)
            apply extM; intro z
            by_cases hzx : z = x
            · subst hzx; exact ⟨fun h => (hx1 h).elim, fun h => (hx2 h).elim⟩
            · have h1 : z ∈ₘ insertM x t₁ ↔ z ∈ₘ t₁ := by rw [mem_insertM]; exact ⟨fun h => h.resolve_left hzx, Or.inr⟩
              have h2 : z ∈ₘ insertM x t₂ ↔ z ∈ₘ t₂ := by rw [mem_insertM]; exact ⟨fun h => h.resolve_left hzx, Or.inr⟩
              rw [← h1, ← h2, hEq]⟩
          exact cardLeM_trans hB'_unc ⟨ψ, hψ_inj⟩
        refine ⟨B, r, hB_sub, hB_unc, fun a b ha hb hab => ?_⟩
        rcases (mem_imageM hins_def).mp ha with ⟨t₁, ht₁, rfl⟩
        rcases (mem_imageM hins_def).mp hb with ⟨t₂, ht₂, rfl⟩
        have htne : t₁ ≠ t₂ := fun hE => hab (congrArg (insertM x) hE)
        have hinter := hB'_ds t₁ t₂ ht₁ ht₂ htne
        apply extM; intro z
        rw [mem_interM, mem_insertM, mem_insertM, mem_insertM, ← hinter, mem_interM]
        tauto
      · push Not at hcase
        have hnz : ∀ s, s ∈ₘ G → ∃ y, y ∈ₘ s := by
          intro s hs
          obtain ⟨e,he⟩ := cardM_cardEq s
          have hm : n ∈ₘ cardM s := by rw [hG_size s hs]; exact mem_succOrdM.mpr (Or.inl rfl)
          exact ⟨_,appM_mem he.1.1 hm⟩
        have finite : ∀ s, s ∈ₘ G → IsFiniteM s := by
          intro s hs
          apply isFiniteM_iff_cardM_mem_omegaM.mpr
          rw [hG_size s hs]
          exact mem_omegaM_succ hn
        obtain ⟨B,sub,big,ds⟩ := disjoint_subfamily reg unc hG_unc finite hnz hcase
        exact ⟨B,emptyM M,sub,big,ds⟩
  set Fn₀ := sepM F (defFn1_cardM.eq_fn (DefFn1.const n₀))
  obtain ⟨B, r, hB_sub, hB_unc, hB_ds⟩ := hind n₀ hn₀ Fn₀ hFn₀_unc
    fun s hs => ((mem_sepM (defFn1_cardM.eq_fn (DefFn1.const n₀))).mp hs).2
  exact ⟨B, r, fun s hs => ((mem_sepM (defFn1_cardM.eq_fn (DefFn1.const n₀))).mp (hB_sub s hs)).1, hB_unc, hB_ds⟩
#print axioms unindexed
end E949.LargeDelta

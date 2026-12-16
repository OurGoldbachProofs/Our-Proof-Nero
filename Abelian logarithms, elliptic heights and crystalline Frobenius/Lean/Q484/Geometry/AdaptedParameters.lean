import Q484.Geometry.Adapted
import Q484.Geometry.CompleteParameters

open CategoryTheory AlgebraicGeometry Module

namespace Q484.Geometry
noncomputable section
variable {K : Type} [Field K] (A : Over (Spec (.of K))) (e : fieldSource K ⟶ A)

theorem sectionValue_restrict {U V : A.left.Opens} (h : V ≤ U)
    (s : Γ(A.left, U)) (hv : pointSupport A e ∈ V) :
    sectionValue V (A.left.presheaf.map (homOfLE h).op s) e.left hv =
      sectionValue U s e.left (h hv) := by
  have he : ⊤ ≤ e.left ⁻¹ᵁ V := by
    intro y _
    change e.left y ∈ V
    have hy : y = (⊥ : PrimeSpectrum K) := Subsingleton.elim (α := PrimeSpectrum K) _ _
    rw [hy]
    exact hv
  exact congrArg (fun g : Γ(A.left, U) ⟶ Γ(Spec (.of K), ⊤) =>
    (Scheme.ΓSpecIso (.of K)).hom (g s)) (e.left.map_appLE he (homOfLE h).op)

def baseConstant (c : K) : Γ(A.left, ⊤) :=
  A.hom.appTop ((Scheme.ΓSpecIso (.of K)).inv c)

theorem sectionValue_baseConstant (c : K) :
    sectionValue ⊤ (baseConstant A c) e.left trivial = c := by
  have hw : e.left ≫ A.hom = 𝟙 (Spec (.of K)) := Over.w e
  unfold sectionValue baseConstant
  have happ : e.left.appLE ⊤ ⊤ (show ⊤ ≤ e.left ⁻¹ᵁ ⊤ from le_rfl) = e.left.appTop :=
    Scheme.Hom.appLE_eq_app e.left (U := ⊤)
  rw [happ]
  change (Scheme.ΓSpecIso (.of K)).hom ((e.left ≫ A.hom).appTop
    ((Scheme.ΓSpecIso (.of K)).inv c)) = c
  rw [hw]
  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of K)).inv_hom_id c

attribute [local instance] Lie.localAlgebra Lie.scalarModule Lie.scalarComm

theorem differential_sub_constant (a : Lie.localRing A e) (c : K) :
    germDifferential A e (a - Lie.constants A e c) = germDifferential A e a := by
  apply LinearMap.ext
  intro D
  let d : Derivation K (Lie.localRing A e) K := D
  change d (a - algebraMap K (Lie.localRing A e) c) = d a
  rw [map_sub, d.map_algebraMap, sub_zero]

theorem completeRegularParameters [FiniteDimensional K (lieSpace A e)]
    {ρ : Type} [Fintype ρ] (D : RegularChart A e ρ)
    (hz : ∀ i, D.evalK e D.he i = 0)
    (hg : LinearIndependent K (germDifferential A e ∘ D.germ)) :
    ∃ (s : Set (Dual K (lieSpace A e))) (_ : Fintype s)
      (C : RegularChart A e s) (b : Basis s K (Dual K (lieSpace A e)))
      (j : ρ ↪ s) (h : C.U ≤ D.U),
      (∀ i, C.coord (j i) = A.left.presheaf.map (homOfLE h).op (D.coord i)) ∧
      (∀ i, C.evalK e C.he i = 0) ∧
      (∀ i, germDifferential A e (C.germ i) = b i) := by
  classical
  obtain ⟨s, fs, B, b, hb, hsub⟩ := completeParameters A e D.germ hg
  choose k hk using fun i => hsub (Set.mem_range_self i)
  let j : ρ ↪ s := ⟨k, fun i l h => hg.injective ((hk i).symm.trans
    ((congrArg b h).trans (hk l)))⟩
  let V := D.U ⊓ B.U
  have hD : V ≤ D.U := inf_le_left
  have hB : V ≤ B.U := inf_le_right
  have he : pointSupport A e ∈ V := ⟨D.he, B.he⟩
  have selectCoord (t : s) : ∃ a : Γ(A.left, V),
      (∀ i, j i = t → a = A.left.presheaf.map (homOfLE hD).op (D.coord i)) ∧
      sectionValue V a e.left he = 0 ∧
      germDifferential A e (A.left.presheaf.germ V _ he a) = b t := by
    by_cases h : t ∈ Set.range j
    · obtain ⟨i, rfl⟩ := h
      refine ⟨A.left.presheaf.map (homOfLE hD).op (D.coord i), ?_, ?_, ?_⟩
      · intro l hl
        rw [j.injective hl]
      · rw [sectionValue_restrict]
        exact hz i
      · rw [A.left.presheaf.germ_res_apply]
        exact (hk i).symm
    · let c := B.evalK e B.he t
      refine ⟨A.left.presheaf.map (homOfLE hB).op (B.coord t) -
        A.left.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op (baseConstant A c),
        fun i hi => (h ⟨i, hi⟩).elim, ?_, ?_⟩
      · have hsubval (a d : Γ(A.left, V)) :
            sectionValue V (a - d) e.left he = sectionValue V a e.left he -
              sectionValue V d e.left he := by
          unfold sectionValue
          rw [map_sub, map_sub]
        rw [hsubval, sectionValue_restrict, sectionValue_restrict, sectionValue_baseConstant]
        exact sub_self c
      · rw [map_sub, A.left.presheaf.germ_res_apply, A.left.presheaf.germ_res_apply]
        exact (differential_sub_constant A e (B.germ t) c).trans (hb t)
  choose a ha using selectCoord
  exact ⟨s, fs, ⟨V, he, a⟩, b, j, hD, fun i => (ha (j i)).1 i rfl,
    fun i => (ha i).2.1, fun i => (ha i).2.2⟩

end
end Q484.Geometry



import Q473Plus.Surface.AdelicCenter
import Q473Plus.Surface.BracketDerived

namespace Q473Plus.Surface
open scoped commutatorElement

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [IsTopologicalGroup G]

theorem closed_commutator (B : Subgroup G) :
    (⁅B.topologicalClosure,B.topologicalClosure⁆ : Subgroup G).topologicalClosure =
      (⁅B,B⁆ : Subgroup G).topologicalClosure := by
  let D := (⁅B,B⁆ : Subgroup G).topologicalClosure
  have closed : IsClosed (D : Set G) := isClosed_closure
  apply le_antisymm
  · apply Subgroup.topologicalClosure_minimal _ _ closed
    apply Subgroup.commutator_le.mpr
    intro x hx y hy
    have cx : Continuous (fun a : G => ⁅a,y⁆) := by
      simp only [commutatorElement_def]
      fun_prop
    refine closure_minimal (s := (B : Set G)) ?_ (closed.preimage cx) hx
    intro a ha
    have cy : Continuous (fun b : G => ⁅a,b⁆) := by
      simp only [commutatorElement_def]
      fun_prop
    refine closure_minimal (s := (B : Set G)) ?_ (closed.preimage cy) hy
    intro b hb
    exact Subgroup.le_topologicalClosure _ (Subgroup.commutator_mem_commutator ha hb)
  · apply Subgroup.topologicalClosure_minimal
    · exact (Subgroup.commutator_mono (Subgroup.le_topologicalClosure B)
        (Subgroup.le_topologicalClosure B)).trans (Subgroup.le_topologicalClosure _)
    · exact isClosed_closure

theorem closed_derived_image (ρ : H →* G) (h : ℕ) :
    ((Subgroup.derivedSeries H h).map ρ).topologicalClosure =
      closedLayer ρ.range.topologicalClosure h := by
  induction h with
  | zero => simp [Subgroup.derivedSeries_zero,closedLayer,MonoidHom.range_eq_map]
  | succ h ih =>
    rw [Subgroup.derivedSeries_succ,Subgroup.map_commutator,closedLayer,← ih,closed_commutator]

theorem derived_log_span {p : ℕ} [Fact p.Prime] (ρ : H →* G)
    (log : G → Matrix (Fin 4) (Fin 4) ℤ_[p]) (cont : Continuous log)
    (D : Subgroup G) (lower : D ≤ ρ.range.topologicalClosure)
    (upper : ρ.range.topologicalClosure ≤ D ⊔ Subgroup.center G) (n : ℕ) :
    Submodule.span ℤ_[p] (Set.range (fun x : Subgroup.derivedSeries H (n+1) => log (ρ x.val))) =
      Submodule.span ℤ_[p] (log '' (closedLayer D (n+1) : Set G)) := by
  apply surface_log_dense log cont _ (fun x : Subgroup.derivedSeries H (n+1) => ρ x.val)
  rw [← central_closed_layers lower upper,← closed_derived_image]
  have eq : Set.range (fun x : Subgroup.derivedSeries H (n+1) => ρ x.val) =
      ((Subgroup.derivedSeries H (n+1)).map ρ : Set G) := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨y.val,y.property,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨⟨y,hy⟩,rfl⟩
  rw [eq]
  rfl

end Q473Plus.Surface


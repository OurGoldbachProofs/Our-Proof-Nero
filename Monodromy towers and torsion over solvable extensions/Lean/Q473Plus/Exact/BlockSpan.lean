import Q473Plus.Exact.PhaseRational
namespace Q473Plus.Exact
open Matrix
variable {F N I J : Type*} [Field F] [DecidableEq I] [DecidableEq N] [Fintype J]

def isolate (i : I) : (N → F) →ₗ[F] (I → N → F) where
  toFun x l := if l = i then x else 0
  map_add' x y := by funext l; by_cases h : l = i <;> simp [h]
  map_smul' c x := by funext l; by_cases h : l = i <;> simp [h]

theorem block_span (v : J → I → N → F) (i : I) (j : N)
    (separate : ∀ k, isolate i (v k i) ∈ Submodule.span F (Set.range v))
    (full : Pi.single j (1 : F) ∈ Submodule.span F (Set.range fun k => v k i)) :
    ∃ a : J → F, ∀ l, ∑ k, a k • v k l = if l = i then Pi.single j (1 : F) else 0 := by
  have sub : Submodule.span F (Set.range fun k => v k i) ≤
      (Submodule.span F (Set.range v)).comap (isolate i) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact separate k
  have h : isolate i (Pi.single j (1 : F)) ∈ Submodule.span F (Set.range v) := sub full
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp h
  exact ⟨a,fun l => by simpa only [Finset.sum_apply,Pi.smul_apply,isolate,LinearMap.coe_mk,AddHom.coe_mk] using congrFun ha l⟩
end Q473Plus.Exact

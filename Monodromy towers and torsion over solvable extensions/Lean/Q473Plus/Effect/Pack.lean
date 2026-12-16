import Q473Plus.Effect.MarkedMatch
import Q473Plus.Effect.Frame

namespace Q473Plus.Effect.Coleman
open Q473.Polar
variable {V : Type*} [NormedAddCommGroup V] [Module ℚ V] {P : ℕ}

abbrev Pairs (V : Type*) := (V × V) × (V × V)

def pack : Pairs V ≃ₗ[ℚ] (Fin 4 → V) where
  toFun x := ![x.1.1,x.1.2,x.2.1,x.2.2]
  invFun x := ((x 0,x 1),(x 2,x 3))
  left_inv x := rfl
  right_inv x := by funext j; fin_cases j <;> rfl
  map_add' x y := by funext j; fin_cases j <;> rfl
  map_smul' a x := by funext j; fin_cases j <;> rfl

theorem pack_mem (L : AddSubgroup V) (x : Pairs V) :
    pack x ∈ fourIntegral L ↔ x ∈ (L.prod L).prod (L.prod L) := by
  constructor
  · intro h
    exact ⟨⟨h 0,h 1⟩,⟨h 2,h 3⟩⟩
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ j
    fin_cases j
    · exact a
    · exact b
    · exact c
    · exact d

theorem pack_subspace (S : Submodule ℚ V) (x : Pairs V) :
    pack x ∈ Submodule.pi Set.univ (fun _ => S) ↔ x ∈ (S.prod S).prod (S.prod S) := by
  constructor
  · intro h
    exact ⟨⟨h 0 trivial,h 1 trivial⟩,⟨h 2 trivial,h 3 trivial⟩⟩
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ j _
    fin_cases j
    · exact a
    · exact b
    · exact c
    · exact d

def reblock (T : Pairs V ≃ₗ[ℚ] Pairs V) : (Fin 4 → V) ≃ₗ[ℚ] (Fin 4 → V) :=
  pack.symm.trans (T.trans pack)

theorem reblock_den (L : AddSubgroup V) (s : PolarPrime P)
    (Z : V × V →+ V × V) (hZ : ∀ x ∈ L.prod L, Z x ∈ L.prod L)
    (x : Fin 4 → V) (hx : x ∈ fourIntegral L) :
    s.p • reblock (polarT s.prime.ne_zero s.a s.c Z) x ∈ fourIntegral L ∧
    s.p • (reblock (polarT s.prime.ne_zero s.a s.c Z)).symm x ∈ fourIntegral L := by
  have h : pack.symm x ∈ (L.prod L).prod (L.prod L) :=
    (pack_mem L _).mp (by rw [LinearEquiv.apply_symm_apply]; exact hx)
  obtain ⟨a,b⟩ := polarT_denominators s.prime.ne_zero s.a s.c Z _ hZ h
  have ha := (pack_mem L _).mpr a
  have hb := (pack_mem L _).mpr b
  rw [map_nsmul] at ha hb
  exact ⟨ha,hb⟩

theorem pack_slice (L : AddSubgroup V) (S : Submodule ℚ V)
    (T : Pairs V ≃ₗ[ℚ] Pairs V) (x : Pairs V) :
    pack x ∈ slice (reblock T) (fourIntegral L) (Submodule.pi Set.univ (fun _ => S)) ↔
      x ∈ slice T ((L.prod L).prod (L.prod L)) ((S.prod S).prod (S.prod S)) := by
  rw [slice_iff, slice_iff, pack_subspace]
  change pack (T.symm (pack.symm (pack x))) ∈ fourIntegral L ∧ _ ↔ _
  rw [LinearEquiv.symm_apply_apply, pack_mem]

end Q473Plus.Effect.Coleman



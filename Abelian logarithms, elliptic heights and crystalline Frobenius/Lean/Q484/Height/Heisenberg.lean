import Q484.Height.MarkReduction

namespace Q484.Height
open Q484.Crystal
variable {I G K : Type} [LinearOrder I] [Fintype I] [Group G] [Field K]

abbrev PairIndex (I : Type) [LinearOrder I] := {p : I × I // p.1 ≤ p.2}

def heisenberg (e n : K) (u : I → K × K) (c : PairIndex I → K) :=
  rawMarkAction (fun p : PairIndex I => p.val.1) (fun p => p.val.2) e n u c

/-- Full central variation follows from simultaneous Kummer lifts with
arbitrary central errors. No central-image assumption is needed. -/
theorem heisenberg_full (e n : K) (he : e ≠ 0) (hn : n ≠ 0) (ht : (2:K) ≠ 0)
    (ρ : G →* Equiv.Perm (Col I (PairIndex I) → K))
    (lifts : ∀ u : I → K × K, ∃ (g : G) (c : PairIndex I → K),
      ∀ x, ρ g x = heisenberg e n u c x) :
    ∀ (u : I → K × K) (c : PairIndex I → K), ∃ g : G,
      ∀ x, ρ g x = heisenberg e n u c x := by
  have center (c d : PairIndex I → K) (u : I → K × K) (x : Col I (PairIndex I) → K) :
      heisenberg e n 0 c (heisenberg e n u d x) = heisenberg e n u (c+d) x := by
    funext a
    cases a <;> simp [heisenberg,rawMarkAction] <;> ring
  have identity (x : Col I (PairIndex I) → K) : heisenberg e n 0 0 x = x := by
    funext a
    cases a <;> simp [heisenberg,rawMarkAction]
  let H : AddSubgroup (PairIndex I → K) :=
    { carrier := {c | ∃ g : G, ∀ x, ρ g x = heisenberg e n 0 c x}
      zero_mem' := by
        refine ⟨1,fun x => ?_⟩
        rw [map_one,identity]
        rfl
      add_mem' := by
        rintro c d ⟨g,hg⟩ ⟨h,hh⟩
        refine ⟨g*h,fun x => ?_⟩
        rw [map_mul,Equiv.Perm.mul_apply,hg,hh,center]
      neg_mem' := by
        rintro c ⟨g,hg⟩
        refine ⟨g⁻¹,fun y => ?_⟩
        obtain ⟨x,rfl⟩ := (ρ g).surjective y
        rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, hg, center,
          neg_add_cancel,identity]
        rfl }
  have htop : H = ⊤ := by
    apply markCenter_full e n he hn ht
    intro u w
    obtain ⟨g,c,hg⟩ := lifts u
    obtain ⟨h,d,hh⟩ := lifts w
    refine ⟨(g*h)*(h*g)⁻¹,fun y => ?_⟩
    obtain ⟨x,rfl⟩ := (ρ (h*g)).surjective y
    rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel_right,
      map_mul,map_mul,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,hg,hh,hh,hg]
    funext a
    cases a <;> simp [heisenberg,rawMarkAction,markBracket,markDet] <;> ring
  intro u c
  obtain ⟨g,d,hg⟩ := lifts u
  have hc : c-d ∈ H := by rw [htop]; trivial
  obtain ⟨h,hh⟩ := hc
  refine ⟨h*g,fun x => ?_⟩
  rw [map_mul,Equiv.Perm.mul_apply,hh,hg,center,sub_add_cancel]

end Q484.Height

import Q484.Curve.ConcreteRank

namespace Q484.Curve

open Module

theorem rank_of_multiple_image {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (f : X →+ Y) (inj : Function.Injective f)
    (full : ∀ y, ∃ t : ℕ, 0 < t ∧ ∃ x, f x = t • y) :
    Module.rank ℤ X = Module.rank ℤ Y := by
  let F := f.toIntLinearMap
  have hr : Module.rank ℤ (LinearMap.range F) = Module.rank ℤ Y := by
    apply le_antisymm (Submodule.rank_le _)
    by_contra! h
    obtain ⟨y,hy⟩ := Submodule.exists_smul_notMem_of_rank_lt h
    obtain ⟨t,ht,x,hx⟩ := full y
    apply hy (t : ℤ) (by omega)
    exact ⟨x, by change f x = (t : ℤ) • y; simpa using hx⟩
  exact (LinearEquiv.ofInjective F inj).rank_eq.trans hr

theorem rank_of_index_lattice {Y : Type} [AddCommGroup Y] {s : ℕ}
    (f : (Fin s → ℤ) →+ Y) (inj : Function.Injective f)
    (idx : f.range.index ≠ 0) : Module.rank ℤ Y = s := by
  have hr := rank_of_multiple_image f inj (by
    intro y
    obtain ⟨n,hn,_,hnx⟩ := AddSubgroup.exists_nsmul_mem_of_index_ne_zero idx y
    exact ⟨n,hn,hnx⟩)
  rw [← hr]
  simp

theorem traceKernelRankFormula {G B : Type} [AddCommGroup G] [AddCommGroup B]
    (tr : G →+ B) (incl : B →+ G) (deg : ∀ x, tr (incl x) = 5 • x)
    {r s : ℕ} (g : (Fin r → ℤ) →+ G) (ig : Function.Injective g)
    (fg : g.range.index ≠ 0)
    (b : (Fin s → ℤ) →+ B) (ib : Function.Injective b) (fb : b.range.index ≠ 0)
    : r = s + Module.finrank ℤ tr.ker := by
  let f : ((Fin s → ℤ) × tr.ker) →+ G :=
    { toFun := fun x => incl (b x.1) + x.2.val
      map_zero' := by simp
      map_add' := by intros; simp; abel }
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    rintro ⟨x,y⟩ h
    change incl (b x) + y.val = 0 at h
    have ht := congrArg tr h
    rw [map_add, deg, show tr y.val = 0 from y.property, add_zero, map_zero,
      ← map_nsmul] at ht
    have hx : (5 : ℕ) • x = 0 := ib (ht.trans (map_zero b).symm)
    have hz : x = 0 := by
      funext i
      have hi := congrFun hx i
      simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul] at hi
      change x i = 0
      omega
    subst x
    simp only [map_zero, zero_add] at h
    exact Prod.ext rfl (Subtype.ext h)
  have hfull : ∀ y, ∃ t : ℕ, 0 < t ∧ ∃ x, f x = t • y := by
    intro y
    obtain ⟨n,hn,_,x,hx⟩ := AddSubgroup.exists_nsmul_mem_of_index_ne_zero fb (tr y)
    have hk : (5*n) • y - incl (b x) ∈ tr.ker := by
      change tr _ = 0
      rw [map_sub, map_nsmul, deg, hx, mul_smul, sub_self]
    exact ⟨5*n, by omega, (x,⟨_,hk⟩), by change incl (b x) + ((5*n) • y - incl (b x)) = _; abel⟩
  have hh := rank_of_multiple_image f inj hfull
  let U := LinearMap.ker ((tr.comp g).toIntLinearMap)
  let j : U →+ tr.ker :=
    { toFun := fun u => ⟨g u.val, u.property⟩
      map_zero' := Subtype.ext (map_zero g)
      map_add' := fun x y => Subtype.ext (map_add g x.val y.val) }
  have ji : Function.Injective j := fun _ _ h => Subtype.ext (ig (congrArg Subtype.val h))
  have jf : ∀ y, ∃ t : ℕ, 0 < t ∧ ∃ x, j x = t • y := by
    intro y
    obtain ⟨t,ht,_,x,hx⟩ := AddSubgroup.exists_nsmul_mem_of_index_ne_zero fg y.val
    have hx' : tr (g x) = 0 := by
      rw [hx,map_nsmul,show tr y.val = 0 from y.property, smul_zero]
    exact ⟨t,ht,⟨x,hx'⟩,Subtype.ext hx⟩
  let J := (AddMonoidHom.id (Fin s → ℤ)).prodMap j
  have Ji : Function.Injective J := by
    intro x y h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    exact Prod.ext h₁ (ji h₂)
  have Jf : ∀ y, ∃ t : ℕ, 0 < t ∧ ∃ x, J x = t • y := by
    rintro ⟨x,y⟩
    obtain ⟨t,ht,z,hz⟩ := jf y
    exact ⟨t,ht,(t • x,z),Prod.ext rfl hz⟩
  have hp := (rank_of_multiple_image J Ji Jf).trans (hh.trans (rank_of_index_lattice g ig fg))
  have ht := congrArg Cardinal.toNat hp
  change finrank ℤ ((Fin s → ℤ) × U) = _ at ht
  rw [Module.finrank_prod] at ht
  simp at ht
  unfold Module.finrank
  rw [← rank_of_multiple_image j ji jf]
  change r = s + finrank ℤ U
  omega

theorem traceKernelRank {G B : Type} [AddCommGroup G] [AddCommGroup B]
    (tr : G →+ B) (incl : B →+ G) (deg : ∀ x, tr (incl x) = 5 • x)
    {r s : ℕ} (g : (Fin r → ℤ) →+ G) (ig : Function.Injective g)
    (fg : g.range.index ≠ 0)
    (b : (Fin s → ℤ) →+ B) (ib : Function.Injective b) (fb : b.range.index ≠ 0)
    (diff : r = s + 2) : Module.finrank ℤ tr.ker = 2 := by
  have he := traceKernelRankFormula tr incl deg g ig fg b ib fb
  omega

end Q484.Curve


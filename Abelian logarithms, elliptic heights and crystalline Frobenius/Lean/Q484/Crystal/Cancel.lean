import Q484.Crystal.Commutator
import Q484.Height.Action

namespace Q484.Crystal
open Q484.Height

variable {G A B K I : Type*} [Group G] [Group A] [Group B]
  [Field K] [LinearOrder I] [Fintype I]

private abbrev Upper (I : Type*) [LinearOrder I] := {p : I × I // p.1 ≤ p.2}

/-- §7, The two actions. The coordinate t is the marked column divided
by n. The product law is the x-column of the torsion-duality action
when the left factor fixes both frames. -/
theorem twoFrame_cancel
    (ρ : G →* A) (π : G →* B) (σ : A →* ((I → K × K) ≃ₗ[K] (I → K × K)))
    (t : G → I → K × K) (z : G → Upper I → K)
    (cocycle : ∀ x y, t (x * y) = t x + σ (ρ x) (t y))
    (e n : K) (he : e ≠ 0) (hn : n ≠ 0) (two : (2 : K) ≠ 0)
    (product : ∀ a b, ρ a = 1 → π a = 1 → ∀ p : Upper I,
      z (a * b) p = z b p + z a p +
        e*n*markDet (t b p.val.1) (t a p.val.2))
    (h : G) (hπ : π h = 1) (hneg : ∀ v, σ (ρ h) v = -v)
    (kummer : ∀ v, ∃ g, ρ g = 1 ∧ t g = v) (d : G) :
    ∀ v c, ∃ g, ρ g = ρ d ∧ π g = π d ∧ t g = v ∧ z g = c := by
  have lift := twoFrame_kummer_surjective ρ π σ t cocycle h hπ hneg kummer two
  have shift (a b : G) (ha : ρ a = 1) : t (a*b) = t a + t b := by
    rw [cocycle, ha, map_one]
    rfl
  have diff (a b : G) (ha : ρ a = 1) (hb : ρ b = 1)
      (pa : π a = 1) (pb : π b = 1) (eq : t a = t b) :
      ∃ g, ρ g = 1 ∧ π g = 1 ∧ t g = 0 ∧ z g = z a - z b := by
    let g := a * b⁻¹
    have ga : g * b = a := by simp [g]
    have gr : ρ g = 1 := by simp [g, ha, hb]
    have gp : π g = 1 := by simp [g, pa, pb]
    have gt : t g = 0 := by
      have E := shift g b gr
      rw [ga, eq] at E
      exact add_right_cancel (E.symm.trans (zero_add _).symm)
    refine ⟨g, gr, gp, gt, ?_⟩
    funext p
    have E := product g b gr gp p
    rw [ga, gt] at E
    simp [markDet] at E
    rw [Pi.sub_apply, E]
    abel
  let S : Set (Upper I → K) := {c | ∃ g, ρ g = 1 ∧ π g = 1 ∧ t g = 0 ∧ z g = c}
  have subclosed : ∀ x y, x ∈ S → y ∈ S → x - y ∈ S := by
    rintro _ _ ⟨a,ha,pa,ta,rfl⟩ ⟨b,hb,pb,tb,rfl⟩
    exact diff a b ha hb pa pb (ta.trans tb.symm)
  have zeroS : (0 : Upper I → K) ∈ S := by
    obtain ⟨a,ha,pa,ta⟩ := lift 0
    have mem : z a ∈ S := ⟨a,ha,pa,ta,rfl⟩
    simpa only [sub_self] using subclosed _ _ mem mem
  have negS : ∀ x, x ∈ S → -x ∈ S := fun x hx => by
    simpa only [zero_sub] using subclosed _ _ zeroS hx
  let H : AddSubgroup (Upper I → K) :=
    { carrier := S
      zero_mem' := zeroS
      neg_mem' := fun {x} hx => negS x hx
      add_mem' := fun {x y} hx hy => by
        simpa only [sub_neg_eq_add] using subclosed x (-y) hx (negS y hy) }
  have full : H = ⊤ := by
    apply markCenter_full e n he hn two H
    intro u w
    obtain ⟨a,ha,pa,ta⟩ := lift u
    obtain ⟨b,hb,pb,tb⟩ := lift w
    have E : z (a*b) - z (b*a) =
        (fun p : Upper I => markBracket e n u w p.val) := by
      funext p
      rw [Pi.sub_apply, product a b ha pa, product b a hb pb, ta, tb]
      unfold markBracket
      ring
    rw [← E]
    exact diff (a*b) (b*a) (by simp [ha,hb]) (by simp [ha,hb])
      (by simp [pa,pb]) (by simp [pa,pb]) (by rw [shift a b ha, shift b a hb, add_comm])
  intro v c
  obtain ⟨a,ha,pa,ta⟩ := lift (v - t d)
  have mem : c - z (a*d) ∈ H := by rw [full]; trivial
  change ∃ g, ρ g = 1 ∧ π g = 1 ∧ t g = 0 ∧ z g = c - z (a*d) at mem
  obtain ⟨b,hb,pb,tb,zb⟩ := mem
  refine ⟨b*(a*d), by simp [ha,hb], by simp [pa,pb], ?_, ?_⟩
  · rw [shift b _ hb, shift a _ ha, tb, ta, zero_add, sub_add_cancel]
  · funext p
    rw [product b _ hb pb, tb, zb]
    simp [markDet]

end Q484.Crystal

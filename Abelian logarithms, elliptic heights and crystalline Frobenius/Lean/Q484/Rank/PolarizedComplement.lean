import Q484.Rank.Milne

namespace Q484.Rank
open Q484.Geometry

variable {ι P G : Type*} [AddCommGroup P] [Group G] [DistribMulAction G P]

/-- The kernel of addition is determined by its first coordinate, an
n-torsion point of C. No connectedness of the full kernel of q is used. -/
theorem polarized_addition (C : AddSubgroup (ι → P)) (n : ℕ)
    (q : (ι → P) →+ (ι → P)) (hmem : ∀ x, q x ∈ C)
    (hres : ∀ a : C, q (a : ι → P) = n • (a : ι → P))
    (hsurj : Function.Surjective (fun a : C => n • a))
    (hfin : Finite {a : C // n • a = 0}) :
    Function.Surjective (complementAddition C q.ker) ∧
      Finite (complementAddition C q.ker).ker := by
  constructor
  · intro x
    obtain ⟨a, ha⟩ := hsurj ⟨q x, hmem x⟩
    have he : n • (a : ι → P) = q x := by
      exact (map_nsmul C.subtype n a).symm.trans (congrArg C.subtype ha)
    have hk : x - (a : ι → P) ∈ q.ker := by
      rw [AddMonoidHom.mem_ker, map_sub, hres, he, sub_self]
    refine ⟨(a, ⟨_, hk⟩), ?_⟩
    change (a : ι → P) + (x - (a : ι → P)) = x
    abel
  · have zero (z : (complementAddition C q.ker).ker) :
        (z.val.1 : ι → P) + (z.val.2 : ι → P) = 0 := z.property
    have tors (z : (complementAddition C q.ker).ker) : n • z.val.1 = 0 := by
      have h := congrArg q (zero z)
      have hk : q (z.val.2 : ι → P) = 0 := z.val.2.property
      rw [map_add, hres, hk, add_zero, map_zero] at h
      apply Subtype.ext
      change C.subtype (n • z.val.1) = 0
      rw [map_nsmul]
      exact h
    let embed : (complementAddition C q.ker).ker → {a : C // n • a = 0} :=
      fun z => ⟨z.val.1, tors z⟩
    apply Finite.of_injective embed
    intro z w he
    have ha : z.val.1 = w.val.1 := congrArg Subtype.val he
    apply Subtype.ext
    refine Prod.ext ha (Subtype.ext ?_)
    have hz := zero z
    rw [ha] at hz
    exact add_left_cancel (hz.trans (zero w).symm)

/-- Input for power_complement_isogeny. Saturation of geometric rows
is a separate descent hypothesis at the degree of the quasi-projection.
The full kernel of q may be disconnected. -/
theorem polarized_complement (C : AddSubgroup (ι → P))
    (geometric : AddSubgroup ((ι → P) →+ P)) (n : ℕ) (hn : 0 < n)
    (q : (ι → P) →+ (ι → P)) (hmem : ∀ x, q x ∈ C)
    (hres : ∀ a : C, q (a : ι → P) = n • (a : ι → P))
    (hequiv : ∀ (σ : G) x, q (σ • x) = σ • q x)
    (hsurj : Function.Surjective (fun a : C => n • a))
    (hfin : Finite {a : C // n • a = 0})
    (hrow : ∀ i, (detectorProjection i).comp q ∈ geometric)
    (hsat : 0 < n → ∀ f : (ι → P) →+ P, n • f ∈ geometric → f ∈ geometric) :
    ∃ L : AddSubgroup (ι → P),
      (∀ σ : G, ∀ y ∈ L, σ • y ∈ L) ∧
      Function.Surjective (complementAddition C L) ∧
      Finite (complementAddition C L).ker ∧
      ∀ (f : (ι → P) →+ P) (i : ι) (m : ℕ),
        (∀ (a : C) (b : L), f ((a : ι → P) + (b : ι → P)) = m • (a : ι → P) i) →
        f ∈ geometric := by
  obtain ⟨hs, hf⟩ := polarized_addition C n q hmem hres hsurj hfin
  refine ⟨q.ker, ?_, hs, hf, ?_⟩
  · intro σ y hy
    change q y = 0 at hy
    rw [AddMonoidHom.mem_ker, hequiv, hy, smul_zero]
  · intro f i m h
    apply hsat hn f
    have eq : n • f = m • (detectorProjection i).comp q := by
      apply AddMonoidHom.ext
      intro x
      obtain ⟨⟨a,b⟩, rfl⟩ := hs x
      change n • f ((a : ι → P) + (b : ι → P)) =
        m • (detectorProjection i) (q ((a : ι → P) + (b : ι → P)))
      have hb : q (b : ι → P) = 0 := b.property
      rw [h, map_add, hres, hb, add_zero, map_nsmul]
      exact smul_comm n m ((a : ι → P) i)
    rw [eq]
    exact geometric.nsmul_mem (hrow i) m

end Q484.Rank

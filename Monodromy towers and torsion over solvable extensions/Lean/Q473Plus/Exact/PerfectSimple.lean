import Q473Plus.Exact.CentralTrace
import Q473Plus.Exact.AbelianIdeal

namespace Q473Plus.Exact
variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]

theorem perfectSimple (S I : Submodule K (Module.End K V))
    (sub : I ≤ S) (ideal : ∀ a ∈ I, ∀ b ∈ S, a*b-b*a ∈ I)
    (lie : ∀ a ∈ S, ∀ b ∈ S, a*b-b*a ∈ S)
    (perfect : S ≤ Submodule.span K {z | ∃ a ∈ S, ∃ b ∈ S, a*b-b*a = z})
    (comm : ∀ a ∈ I, ∀ b ∈ I, a*b = b*a)
    (W : Submodule K V) (ne : W ≠ ⊥) (inv : invariantSet S W)
    (simple : ∀ T ≤ W, T ≠ ⊥ → invariantSet S T → W ≤ T) :
    ∀ z ∈ I, ∀ v ∈ W, z v = 0 := by
  obtain ⟨π,hπ⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  let C : Module.End K V →ₗ[K] Module.End K W :=
    { toFun := fun a => π.comp (a.comp W.subtype)
      map_add' := by intro a b; ext v; simp
      map_smul' := by intro c a; ext v; simp }
  have act (a : Module.End K V) (ha : a ∈ S) (x : W) : (C a x).val = a x.val := by
    let y : W := ⟨a x.val,inv a ha _ x.property⟩
    exact congrArg Subtype.val (DFunLike.congr_fun hπ y)
  have mul (a b : Module.End K V) (hb : b ∈ S) : C (a*b) = C a * C b := by
    apply LinearMap.ext
    intro v
    change π (a (b v.val)) = π (a (C b v).val)
    rw [act b hb]
  let U := C '' (S : Set (Module.End K V))
  intro z hz v hv
  have cz : C z = 0 := by
    apply centralTrace U
    · rintro _ ⟨a,ha,rfl⟩
      rw [← mul z a ha,← mul a z (sub hz),← sub_eq_zero,← map_sub]
      apply LinearMap.ext
      intro x
      change π ((z*a-a*z) x.val) = 0
      rw [abelianOnSimple S I sub ideal lie comm W ne inv simple z hz a ha _ x.property,map_zero]
    · let T := Submodule.span K {w | ∃ a ∈ U, ∃ b ∈ U, a*b-b*a = w}
      have le : S ≤ T.comap C := by
        refine perfect.trans (Submodule.span_le.mpr ?_)
        rintro _ ⟨a,ha,b,hb,rfl⟩
        change C (a*b-b*a) ∈ T
        rw [map_sub,mul a b hb,mul b a ha]
        exact Submodule.subset_span ⟨C a,⟨a,ha,rfl⟩,C b,⟨b,hb,rfl⟩,rfl⟩
      exact le (sub hz)
    · intro T ht st
      have hne : T.map W.subtype ≠ ⊥ := by
        obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ht
        intro h
        have mem : x.val ∈ T.map W.subtype := ⟨x,hx,rfl⟩
        rw [h] at mem
        exact nx (Subtype.ext mem)
      have stable : invariantSet S (T.map W.subtype) := by
        rintro a ha _ ⟨x,hx,rfl⟩
        exact ⟨C a x,st _ ⟨a,ha,rfl⟩ x hx,act a ha x⟩
      have full := simple _ (by rintro _ ⟨x,_,rfl⟩; exact x.property) hne stable
      apply eq_top_iff.mpr
      intro x _
      obtain ⟨y,hy,eq⟩ := full x.property
      exact (show y = x from Subtype.ext eq) ▸ hy
  have eq := act z (sub hz) ⟨v,hv⟩
  rw [cz] at eq
  exact eq.symm

end Q473Plus.Exact

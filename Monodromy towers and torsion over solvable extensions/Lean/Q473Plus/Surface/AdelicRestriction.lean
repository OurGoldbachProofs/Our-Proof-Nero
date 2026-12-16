import Q473Plus.Exact.RealizationProduct

namespace Q473Plus.Surface
open Q473Plus.Exact.Words
open scoped commutatorElement

variable {I G : Type*} [Group G] {F : I → Type*} [∀ i, Group (F i)]


def restrictAt (ρ : G →* ∀ i, F i) (s : Finset I) (U : ∀ i, Subgroup (F i)) :
    Subgroup G where
  carrier := {g | ∀ i ∈ s, ρ g i ∈ U i}
  one_mem' := by intro i _; simp
  mul_mem' := by
    intro x y hx hy i hi
    simpa using (U i).mul_mem (hx i hi) (hy i hi)
  inv_mem' := by
    intro x hx i hi
    simpa using (U i).inv_mem (hx i hi)

theorem restrictAt_open [TopologicalSpace G] [∀ i, TopologicalSpace (F i)]
    (ρ : G →* ∀ i, F i) (cont : Continuous ρ)
    (s : Finset I) (U : ∀ i, Subgroup (F i)) (op : ∀ i ∈ s, IsOpen (U i : Set (F i))) :
    IsOpen (restrictAt ρ s U : Set G) := by
  have e : (restrictAt ρ s U : Set G) =
      ⋂ i : ↥s, {g | ρ g i.val ∈ U i.val} := by
    ext g
    change (∀ i ∈ s, ρ g i ∈ U i) ↔ _
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h i => h i i.property, fun h i hi => h ⟨i,hi⟩⟩
  rw [e]
  exact isOpen_iInter_of_finite fun i => (op i i.property).preimage
    ((continuous_apply i.val).comp cont)

/-- Square roots in compact inverse limits of finite odd-order groups. -/
theorem oddTower_square {H : Type*} [Group H] [TopologicalSpace H] [CompactSpace H]
    [IsTopologicalGroup H] (T : ℕ → Subgroup H)
    (closed : ∀ n, IsClosed (T n : Set H)) (anti : Antitone T)
    (sep : ∀ x, (∀ n, x ∈ T n) → x = 1)
    (odd : ∀ n (x : H), ∃ k : ℕ, x ^ (2*k+1) ∈ T n)
    (x : H) : ∃ y : H, y^2 = x := by
  choose k hk using fun n => odd n x
  let v := fun n => x ^ (k n+1)
  obtain ⟨y, hy⟩ := exists_clusterPt_of_compactSpace (Filter.map v Filter.atTop)
  have hp : MapClusterPt y Filter.atTop v := hy
  refine ⟨y,mul_inv_eq_one.mp (sep (y^2*x⁻¹) ?_)⟩
  intro n
  have hc : IsClosed {z : H | z^2*x⁻¹ ∈ T n} :=
    (closed n).preimage ((continuous_id.pow 2).mul continuous_const)
  apply hc.mem_of_mapClusterPt hp
  refine Filter.eventually_atTop.2 ⟨n,?_⟩
  intro m hm
  change (x ^ (k m+1))^2*x⁻¹ ∈ T n
  rw [← pow_mul, show (k m+1)*2 = (2*k m+1)+1 by omega, pow_succ,
    mul_assoc,mul_inv_cancel,mul_one]
  exact anti hm (hk m)

/-- At the prescribed places the sign character kills all supported squares. -/
theorem restrictAt_exact (ρ : G →* ∀ i, F i)
    (image : ρ.range.index = 2)
    (s : Finset I) (U : ∀ i, Subgroup (F i)) (p : I) (hp : p ∈ s)
    (square : ∀ x : U p, ∃ y : U p, y^2 = x) :
    (restrictAt ρ s U).map ((Pi.evalMonoidHom F p).comp ρ) = U p := by
  classical
  ext x
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact hg p hp
  · intro hx
    obtain ⟨y,hy⟩ := square ⟨x,hx⟩
    let z := Function.update (1 : ∀ i, F i) p y.val
    have hz : z^2 ∈ ρ.range := by
      rw [pow_two]
      exact Subgroup.mul_self_mem_of_index_two image z
    obtain ⟨g,hg⟩ := hz
    have eq : ρ g p = x := by
      rw [hg]
      simpa [z] using congrArg (fun t : U p => t.val) hy
    refine ⟨g,?_,eq⟩
    intro i hi
    by_cases h : i = p
    · subst i
      rwa [eq]
    · rw [hg]
      simp [z,h]

/-- Every commutator supported away from the finite list lifts after restriction. -/
theorem restrictAt_comm (ρ : G →* ∀ i, F i)
    (image : ρ.range.index = 2) (s : Finset I) (U : ∀ i, Subgroup (F i))
    (p : I) (hp : p ∉ s) (x y : F p) :
    ∃ g : restrictAt ρ s U, ρ g.val p = ⁅x,y⁆ := by
  classical
  let a := Function.update (1 : ∀ i, F i) p x
  let b := Function.update (1 : ∀ i, F i) p y
  have hz : ⁅a,b⁆ ∈ ρ.range := by
    simp only [commutatorElement_def,Subgroup.mul_mem_iff_of_index_two image,
      Subgroup.inv_mem_iff]
    tauto
  obtain ⟨g,hg⟩ := hz
  have h : g ∈ restrictAt ρ s U := by
    intro i hi
    have hn : i ≠ p := fun e => hp (e ▸ hi)
    rw [hg]
    simp [commutatorElement_def,a,b,hn]
  refine ⟨⟨g,h⟩,?_⟩
  change ρ g p = _
  rw [hg]
  simp [commutatorElement_def,a,b]

theorem proOdd_square {H : Type*} [Group H] [TopologicalSpace H] [CompactSpace H]
    [IsTopologicalGroup H] {p : ℕ} (odd : Odd p) {K : ℕ → Type*}
    [∀ j, Group (K j)] (π : ∀ j, H →* K j) (hp : ∀ j, IsPGroup p (K j))
    (closed : ∀ j, IsClosed ((π j).ker : Set H))
    (anti : Antitone fun j => (π j).ker)
    (sep : ∀ x, (∀ j, π j x = 1) → x = 1)
    (x : H) : ∃ y : H, y^2 = x := by
  apply oddTower_square (fun j => (π j).ker) closed anti sep _ x
  intro j z
  obtain ⟨k,hk⟩ := hp j (π j z)
  obtain ⟨m,hm⟩ := (show Odd (p ^ k) from odd.pow)
  refine ⟨m,?_⟩
  rw [MonoidHom.mem_ker,map_pow,← hm]
  exact hk

end Q473Plus.Surface


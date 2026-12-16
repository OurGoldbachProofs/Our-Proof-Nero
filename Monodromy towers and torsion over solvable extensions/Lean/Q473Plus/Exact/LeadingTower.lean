import Q473Plus.Exact.LeadingTerm
namespace Q473Plus.Exact.Words
open Q473Plus.Surface Q473Plus.Lie
open scoped commutatorElement
variable {p n t d : ℕ} [Fact p.Prime] {I G V : Type*} [Fintype I] [DecidableEq I]
    [Group G] [AddCommGroup V] [Module ℤ_[p] V]
    {w : I → ℤ} {π : G →* (Matrix I I ℤ_[p])ˣ}
    {F : V →ₗ[ℤ_[p]] Matrix I I ℤ_[p]}

theorem leading_zero (π : G →* (Matrix I I ℤ_[p])ˣ) (n : ℕ) (w : I → ℤ) (t d : ℕ) :
    leadingTerm π n w t d 1 0 :=
  ⟨(weightedErrorGroup π n w t).one_mem,by simp⟩

def leadingGroup (π : G →* (Matrix I I ℤ_[p])ˣ) (n : ℕ) (w : I → ℤ)
    (t d : ℕ) (hd : d ≤ t) (F : V →ₗ[ℤ_[p]] Matrix I I ℤ_[p])
    (M : Submodule ℤ_[p] V) : Subgroup G where
  carrier := {g | ∃ x ∈ M, leadingTerm π n w t d g (F x)}
  one_mem' := ⟨0,M.zero_mem,by rw [map_zero]; exact leading_zero _ _ _ _ _⟩
  mul_mem' := by
    rintro g h ⟨x,hx,a⟩ ⟨y,hy,b⟩
    exact ⟨x+y,M.add_mem hx hy,by rw [map_add]; exact a.mul hd b⟩
  inv_mem' := by
    rintro g ⟨x,hx,a⟩
    exact ⟨-x,M.neg_mem hx,by rw [map_neg]; exact a.inv hd⟩

def realizesLayer (π : G →* (Matrix I I ℤ_[p])ˣ) (n : ℕ) (w : I → ℤ) (t d : ℕ)
    (F : V →ₗ[ℤ_[p]] Matrix I I ℤ_[p]) (M : Submodule ℤ_[p] V) (H : Subgroup G) : Prop :=
  (∀ g ∈ H, ∃ x ∈ M, leadingTerm π n w t d g (F x)) ∧
  (∀ x ∈ M, ∃ g ∈ H, leadingTerm π n w t d g (F x))

theorem realizesLayer.step {M : Submodule ℤ_[p] V} {H : Subgroup G}
    (a : realizesLayer π n w t d F M H) (hd : d ≤ t)
    (B : V →ₗ[ℤ_[p]] V →ₗ[ℤ_[p]] V)
    (br : ∀ x y, F (B x y) = F x * F y - F y * F x) :
    realizesLayer π n w (t+t) d F (bracketSpan B M) ⁅H,H⁆ := by
  constructor
  · change ⁅H,H⁆ ≤ leadingGroup π n w (t+t) d (by omega) F (bracketSpan B M)
    apply Subgroup.commutator_le.mpr
    intro g hg h hh
    obtain ⟨x,hx,u⟩ := a.1 g hg
    obtain ⟨y,hy,v⟩ := a.1 h hh
    exact ⟨B x y,Submodule.subset_span ⟨x,hx,y,hy,rfl⟩,by rw [br]; exact u.comm hd v⟩
  intro z hz
  suffices ∀ c : ℤ_[p], ∃ g ∈ ⁅H,H⁆, leadingTerm π n w (t+t) d g (F (c • z)) by
    simpa using this 1
  unfold bracketSpan at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    rintro c
    obtain ⟨x,hx,y,hy,rfl⟩ := hz
    obtain ⟨g,hg,u⟩ := a.2 _ (M.smul_mem c hx)
    obtain ⟨h,hh,v⟩ := a.2 y hy
    refine ⟨⁅g,h⁆,Subgroup.commutator_mem_commutator hg hh,?_⟩
    have eq : B (c • x) y = c • B x y := by rw [map_smul]; rfl
    rw [← eq,br]
    exact u.comm hd v
  | zero =>
    intro c
    exact ⟨1,Subgroup.one_mem _,by rw [smul_zero,map_zero]; exact leading_zero _ _ _ _ _⟩
  | add x y _ _ ih jh =>
    intro c
    obtain ⟨g,hg,u⟩ := ih c
    obtain ⟨h,hh,v⟩ := jh c
    exact ⟨g*h,Subgroup.mul_mem _ hg hh,by rw [smul_add,map_add]; exact u.mul (by omega) v⟩
  | smul a x _ ih =>
    intro c
    rw [smul_smul]
    exact ih _
end Q473Plus.Exact.Words

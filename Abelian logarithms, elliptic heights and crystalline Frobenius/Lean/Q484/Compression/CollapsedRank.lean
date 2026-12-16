import Q484.Compression.RetainedRank
import Q484.Compression.CollapseCorner
import Q484.Compression.SplitCorner

noncomputable section
namespace Q484.Compression
open MvPolynomial

variable {σ U : Type*} [Fintype σ] [DecidableEq σ] [Fintype U] [DecidableEq U]
    (full : Finset σ) (H : Matrix ↥full U ℂ)

def collapsedFull (P U : Type*) [Fintype U] : Finset (P ⊕ U) :=
  Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩

def collapsedSub (A : Matrix σ σ ℂ) :=
  cornerCollapse
    (A.submatrix (fun i : ↥(fullᶜ) => i.val) (fun i : ↥(fullᶜ) => i.val))
    (A.submatrix (fun i : ↥(fullᶜ) => i.val) (fun i : ↥full => i.val)) H

theorem collapsed_fixed (A : Matrix σ σ ℂ)
    (x : ↥(fullᶜ) ⊕ U) (hx : x ∈ collapsedFull ↥(fullᶜ) U) :
    linearFormSub (collapsedSub full H A) x = X x := by
  obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hx
  exact cornerCollapse_fixed _ _ H u

theorem collapsed_inverse (A B : Matrix σ σ ℂ)
    (fa : ∀ i ∈ full, ∀ j, A i j = if i = j then 1 else 0)
    (fb : ∀ i ∈ full, ∀ j, B i j = if i = j then 1 else 0)
    (h : A * B = 1) :
    collapsedSub full H A * collapsedSub full H B = 1 :=
  cornerCollapse_mul _ _ _ _ H (splitCorner_blocks_mul full A B fa fb h)

theorem collapsed_conjugation (A B : Matrix σ σ ℂ)
    (fa : ∀ i ∈ full, ∀ j, A i j = if i = j then 1 else 0)
    (fb : ∀ i ∈ full, ∀ j, B i j = if i = j then 1 else 0)
    (h : B * A = 1) (h' : A * B = 1) (m J : ℕ)
    (p : MvPolynomial (↥(fullᶜ) ⊕ U) ℂ)
    (hd : 0 < ((collapsedFull ↥(fullᶜ) U)ᶜ).card) :
    let F := collapsedFull ↥(fullᶜ) U
    let C := retainedMatrix F m J (subEnd (collapsedSub full H A))
    let D := retainedMatrix F m J (subEnd (collapsedSub full H B))
    let M := retainedMatrix F m J (polyMul p)
    let T := retainedMatrix F m J (polyMul (aeval (linearFormSub (collapsedSub full H A)) p))
    C * D = 1 ∧ D * C = 1 ∧ J * (T - C * M * D).rank ≤
      (Fᶜ).card * (Fintype.card U * (m-1)) * Fintype.card (RetainedBox F m J) := by
  intro F C D M T
  obtain ⟨h₁,h₂,h₃⟩ := retained_conjugation F m J (collapsedSub full H A)
    (collapsedSub full H B) (collapsed_fixed full H A) (collapsed_fixed full H B)
    (collapsed_inverse full H B A fb fa h) (collapsed_inverse full H A B fa fb h') p hd
  have hc : F.card = Fintype.card U := by simp [F, collapsedFull]
  exact ⟨h₁,h₂,h₃.trans_eq (congrArg (fun n => (Fᶜ).card * (n * (m-1)) *
    Fintype.card (RetainedBox F m J)) hc)⟩

end Q484.Compression

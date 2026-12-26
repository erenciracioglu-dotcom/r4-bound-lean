module

public import FourTermBound.DVColumnOrder

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Cubes
namespace Count
open DM
variable {n j l m q : ℕ} {H G : AddSubgroup (Pt j)} {i : Fin j} {x : Pt j}

def Low (i : Fin j) (x : Pt j) := ∀ k, i < k → x k = 0

def First (H : AddSubgroup (Pt j)) (i : Fin j) (r : ℤ) :=
  0 < r ∧ ∀ x ∈ H, Low i x → 0 < x i → r ≤ x i

lemma Periods.first (h : Periods H m) (i : Fin j) :
    ∃ x ∈ H, Low i x ∧ x i ≤ (m:ℤ) ∧ First H i (x i) := by
  obtain ⟨a,ha,ham,he⟩ := h i
  let P (b : ℕ) := 0 < b ∧ ∃ x ∈ H, Low i x ∧ x i = (b:ℤ)
  have hp : P a :=
    ⟨ha,_,he,fun k hk => by simp [axis_eq,hk.ne],by simp [axis_eq]⟩
  have hh : ∃ b, P b := ⟨a,hp⟩
  obtain ⟨hu,y,hy,h₁,h₂⟩ := Nat.find_spec hh
  refine ⟨y,hy,h₁,?_,?_⟩
  · rw [h₂]
    exact_mod_cast (Nat.find_min' hh hp).trans ham
  rw [h₂]
  refine ⟨by exact_mod_cast hu,?_⟩
  intro x hx hl hx'
  have hb : P (x i).toNat := ⟨by omega,x,hx,hl,(Int.toNat_of_nonneg hx'.le).symm⟩
  have hf := Nat.find_min' hh hb
  omega

lemma Periods.reduce (h : Periods H m) (i : Fin j) :
    ∃ y ∈ H, Low i y ∧ First H i (y i) ∧ ∀ t, 0 ≤ y t ∧ y t ≤ (m:ℤ) := by
  obtain ⟨x,hx,hl,hu,hf⟩ := h.first i
  choose a ha hm he using h
  let z (t : Fin j) := if t < i then x t / (a t:ℤ) else 0
  let y := x - ∑ t, z t • axis t (a t)
  have hy : y ∈ H := H.sub_mem hx (H.sum_mem fun t _ => H.zsmul_mem (he t) _)
  have eq (t : Fin j) : y t = x t - z t * (a t:ℤ) := by
    simp [y,Pt,Finset.sum_apply,axis_eq,zsmul_eq_mul,mul_ite]
  have eq' (t : Fin j) (ht : i ≤ t) : y t = x t := by
    simp [eq,z,not_lt_of_ge ht]
  refine ⟨y,hy,fun t ht => (eq' t ht.le).trans (hl _ ht),by rw [eq' _ le_rfl]; exact hf,?_⟩
  intro t
  rcases lt_trichotomy t i with hti|rfl|hti
  · rw [eq]
    simp only [z,ite_eq_left hti,mul_comm (x t / _),← Int.emod_def]
    have ht : (0:ℤ) < a t := by exact_mod_cast ha t
    exact ⟨Int.emod_nonneg _ ht.ne',(Int.emod_lt_of_pos _ ht).le.trans (Int.ofNat_le.mpr (hm t))⟩
  · rw [eq' _ le_rfl]
    exact ⟨hf.1.le,hu⟩
  rw [eq' _ hti.le,hl _ hti]
  simp

end Count
end Cubes
end FourTerm

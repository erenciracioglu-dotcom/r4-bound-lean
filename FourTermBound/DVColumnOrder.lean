module

public import FourTermBound.DVCubeSubset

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

def axis (i : Fin j) (z : ℤ) : Pt j := z • unitAt i

lemma axis_eq (i : Fin j) (z : ℤ) (t : Fin j) :
    axis i z t = if i=t then z else 0 := by
  simp [axis,unitAt,eq_comm]

def Periods (H : AddSubgroup (Pt j)) (m : ℕ) :=
  ∀ i, ∃ a : ℕ, 0 < a ∧ a ≤ m ∧ axis i a ∈ H

def Spaced (H : AddSubgroup (Pt j)) (i : Fin j) (m : ℕ) :=
  ∀ z : ℤ, 0 < z → axis i z ∈ H → (m:ℤ) ≤ z

lemma order (h : Covers H q) (hq : 0 < q) (i : Fin j) :
    ∃ a : ℕ, 0 < a ∧ a ≤ q ∧ axis i a ∈ H ∧ Spaced H i a := by
  have he : ∃ a : ℕ, 0 < a ∧ axis i a ∈ H := by
    refine ⟨q,hq,?_⟩
    rw [axis,Nat.cast_smul_eq_nsmul]
    exact h _
  have hf := Nat.find_spec he
  refine ⟨_,hf.1,Nat.find_min' he ⟨hq,?_⟩,hf.2,?_⟩
  · rw [axis,Nat.cast_smul_eq_nsmul]
    exact h _
  intro z hz hm
  have ht : (z.toNat:ℤ) = z := Int.toNat_of_nonneg hz.le
  rw [← ht] at hm ⊢
  exact_mod_cast Nat.find_min' he (show 0 < z.toNat ∧ axis i z.toNat ∈ H from
    ⟨by omega,hm⟩)

lemma largest (h : Covers H q) (hq : 0 < q) (hj : 0 < j) :
    ∃ m, 0 < m ∧ m ≤ q ∧ Periods H m ∧ ∃ i, Spaced H i m := by
  choose a h₁ h₂ h₃ h₄ using order h hq
  obtain ⟨i,_,hi⟩ := exists_max_image univ a ⟨⟨0,hj⟩,mem_univ _⟩
  exact ⟨a i,h₁ i,h₂ i,(fun t => ⟨a t,h₁ t,hi t (mem_univ _),h₃ t⟩),i,h₄ i⟩

lemma Periods.index (h : Periods H m) :
    0 < H.index ∧ H.index ≤ m^(j*j) := by
  choose a ha hu he using h
  let r := ∏ i, a i
  have hr : 0 < r := prod_pos fun i _ => ha i
  have hc : Covers H r := by
    apply Covers.units
    intro i
    obtain ⟨k,hk⟩ := dvd_prod_of_mem a (mem_univ i)
    change (∏ i, a i) • unitAt i ∈ H
    rw [hk,mul_comm,mul_smul]
    apply H.nsmul_mem
    simpa only [axis,Nat.cast_smul_eq_nsmul] using he i
  have hs : r ≤ m^j := by
    simpa only [prod_const,card_univ,Fintype.card_fin] using
      prod_le_prod (s:=univ) (fun i _ => hu i)
  refine ⟨hc.finite hr,?_⟩
  have hx := Nat.le_of_dvd (pow_pos hr _) hc.index_dvd
  rw [Fintype.card_fin] at hx
  rw [pow_mul]
  exact hx.trans (Nat.pow_le_pow_left hs _)

end Count
end Cubes
end FourTerm

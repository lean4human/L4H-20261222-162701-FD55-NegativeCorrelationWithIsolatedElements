import Target
import Mathlib

def corrX : Fin 17 × Fin 17 := (0,14)
def corrY : Fin 17 × Fin 17 := (2,13)
def corrZ : Fin 17 × Fin 17 := (1,13)
def corrW : Fin 17 × Fin 17 := (1,15)

def corrEmbedding : Fin 13 ↪ Fin 17 × Fin 17 where
  toFun i := (⟨i.val+3,by have := i.isLt; omega⟩,⟨12-i.val,by omega⟩)
  inj' a b h := by
    have he := congrArg (fun p : Fin 17 × Fin 17 => p.1.val) h
    apply Fin.ext
    exact Nat.add_right_cancel he

def corrCore : Finset (Fin 17 × Fin 17) := {corrX,corrY,corrZ,corrW}
def corrIsolates : Finset (Fin 17 × Fin 17) := Finset.univ.map corrEmbedding

theorem corr_core_lessthan (a b : Fin 17 × Fin 17) (ha : a ∈ corrCore) (hb : b ∈ corrCore) :
    a < b ↔ (a = corrX ∧ b = corrW) ∨ (a = corrZ ∧ b = corrY) ∨
      (a = corrZ ∧ b = corrW) := by
  simp only [corrCore,Finset.mem_insert,Finset.mem_singleton] at ha hb
  rcases ha with rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl <;> rw [lt_iff_le_not_ge] <;> simp [corrX,corrY,corrZ,corrW,Prod.le_def]

theorem corr_separate : Separate corrCore corrIsolates := by
  have h (a : Fin 17 × Fin 17) (ha : a ∈ corrCore) (i : Fin 13) :
      a.1.val < (corrEmbedding i).1.val ∧ (corrEmbedding i).2.val < a.2.val := by
    simp only [corrCore,Finset.mem_insert,Finset.mem_singleton] at ha
    change a.1.val < i.val+3 ∧ 12-i.val < a.2.val
    rcases ha with rfl|rfl|rfl|rfl
    · change 0 < i.val+3 ∧ 12-i.val < 14; omega
    · change 2 < i.val+3 ∧ 12-i.val < 13; omega
    · change 1 < i.val+3 ∧ 12-i.val < 13; omega
    · change 1 < i.val+3 ∧ 12-i.val < 15; omega
  constructor
  · apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hb
    have he := (h a ha i).1
    rw [hi] at he
    exact (lt_irrefl _ he)
  · intro a ha b hb
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hb
    obtain ⟨h₁,h₂⟩ := h a ha i
    exact ⟨fun le => (not_le_of_gt h₂) (show a.2.val ≤ (corrEmbedding i).2.val from le.2),
      fun le => (not_le_of_gt h₁) (show (corrEmbedding i).1.val ≤ a.1.val from le.1)⟩

theorem corr_isolates_antichain (a : Fin 17 × Fin 17) (ha : a ∈ corrIsolates)
    (b : Fin 17 × Fin 17) (hb : b ∈ corrIsolates) : ¬ a < b := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hb
  intro h
  obtain ⟨h₁,h₂⟩ := le_of_lt h
  change i.val+3 ≤ j.val+3 at h₁
  change 12-i.val ≤ 12-j.val at h₂
  have hi := i.isLt
  have hj := j.isLt
  have he : i=j := Fin.ext (by omega)
  rw [he] at h
  exact lt_irrefl _ h

theorem corrWitness :
    FourWithIsolates corrCore corrIsolates corrX corrY corrZ corrW := by
  refine ⟨rfl,by decide,(fun a ha b hb => corr_core_lessthan a b ha hb),?_,corr_separate,corr_isolates_antichain⟩
  simp [corrIsolates]

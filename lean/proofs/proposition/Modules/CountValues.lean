import CoreCount

variable {α : Type} [DecidableEq α]

theorem distinctFour {s : Finset α} {x y z w : α} (hs : s={x,y,z,w}) (hc : s.card=4) :
    x≠y ∧ x≠z ∧ x≠w ∧ y≠z ∧ y≠w ∧ z≠w := by
  subst s
  have hcard : ∀ a b c : α, ({a,b,c} : Finset α).card ≤ 3 := by
    intro a b c
    calc
      _ ≤ ({b,c} : Finset α).card + 1 := Finset.card_insert_le _ _
      _ ≤ 3 := by
        have he := Finset.card_insert_le b ({c} : Finset α)
        simp at he
        omega
  have hxy : x ≠ y := by
    intro h
    have he : ({x,y,z,w} : Finset α) = {y,z,w} := by simp [h]
    rw [he] at hc
    have := hcard y z w
    omega
  refine ⟨hxy,?_,?_,?_,?_,?_⟩
  · intro h
    have he : ({x,y,z,w} : Finset α) = {y,z,w} := by
      ext a; simp only [Finset.mem_insert,Finset.mem_singleton,h]; tauto
    rw [he] at hc
    have := hcard y z w
    omega
  · intro h
    have he : ({x,y,z,w} : Finset α) = {y,z,w} := by
      ext a; simp only [Finset.mem_insert,Finset.mem_singleton,h]; tauto
    rw [he] at hc
    have := hcard y z w
    omega
  · intro h
    have he : ({x,y,z,w} : Finset α) = {x,z,w} := by simp [h]
    rw [he] at hc
    have := hcard x z w
    omega
  · intro h
    have he : ({x,y,z,w} : Finset α) = {x,z,w} := by
      ext a; simp only [Finset.mem_insert,Finset.mem_singleton,h]; tauto
    rw [he] at hc
    have := hcard x z w
    omega
  · intro h
    have he : ({x,y,z,w} : Finset α) = {x,y,w} := by simp [h]
    rw [he] at hc
    have := hcard x y w
    omega

noncomputable def enumerationEquiv {s : Finset α} {n : ℕ} (f : Fin n → α)
    (he : s = Finset.univ.image f) (hf : Function.Injective f) : Fin n ≃ s :=
  Equiv.ofBijective (fun i => ⟨f i,he.symm ▸ Finset.mem_image_of_mem f (Finset.mem_univ _)⟩)
    ⟨fun _ _ h => hf (congrArg Subtype.val h),by
      intro x
      have hx := x.property
      have hx' : (x : α) ∈ Finset.univ.image f := he ▸ hx
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hx'
      exact ⟨i,Subtype.ext hi⟩⟩

theorem enumerationEquiv_val {s : Finset α} {n : ℕ} (f : Fin n → α)
    (he : s = Finset.univ.image f) (hf : Function.Injective f) (i : Fin n) :
    ((enumerationEquiv f he hf i : s) : α) = f i := rfl

variable [PartialOrder α]

theorem coreCountFour {s B : Finset α} {x y z w : α} (h : FourWithIsolates s B x y z w) :
    numLE (s) = 5 := by
  rcases h with ⟨hs,hc,hr,hB,hsep,hanti⟩
  obtain ⟨hxy,hxz,hxw,hyz,hyw,hzw⟩ := distinctFour hs hc
  have hmem (a : α) : a∈s ↔ a=x ∨ a=y ∨ a=z ∨ a=w := by simp [hs]
  let a4 : Fin 4 → α := ![x,y,z,w]
  have ha4 : s=Finset.univ.image a4 := by
    rw [hs]
    ext a
    simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro (rfl|rfl|rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
      · exact ⟨3,rfl⟩
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp [a4]
  have h4inj : Function.Injective a4 := by
    intro i j e
    fin_cases i <;> fin_cases j <;> simp_all [a4]
  let e4 := enumerationEquiv a4 ha4 h4inj
  rw [count_pattern e4 corrFourRel, corrFour_count]
  intro i j
  change a4 i < a4 j ↔ _
  rw [hr _ (by rw [ha4]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
    _ (by rw [ha4]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))]
  fin_cases i <;> fin_cases j <;> simp [corrFourRel,a4,hxy,hxz,hxw,hyz,hyw,hzw,
    Ne.symm hxy,Ne.symm hxz,Ne.symm hxw,Ne.symm hyz,Ne.symm hyw,Ne.symm hzw]

theorem coreCountNoX {s B : Finset α} {x y z w : α} (h : FourWithIsolates s B x y z w) :
    numLE (s.erase x) = 2 := by
  rcases h with ⟨hs,hc,hr,hB,hsep,hanti⟩
  obtain ⟨hxy,hxz,hxw,hyz,hyw,hzw⟩ := distinctFour hs hc
  have hmem (a : α) : a∈s ↔ a=x ∨ a=y ∨ a=z ∨ a=w := by simp [hs]
  have hX : s.erase x = {y,z,w} := by
    ext a
    simp only [Finset.mem_erase,hmem,Finset.mem_insert,Finset.mem_singleton]
    aesop
  let ax : Fin 3 → α := ![y,z,w]
  have hax : s.erase x = Finset.univ.image ax := by
    rw [hX]
    ext a
    simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro (rfl|rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp [ax]
  have hxinj : Function.Injective ax := by
    intro i j e
    fin_cases i <;> fin_cases j <;> simp_all [ax]
  let ex := enumerationEquiv ax hax hxinj
  rw [count_pattern ex corrNoXRel, corrNoX_count]
  intro i j
  rw [hr _ (Finset.mem_of_mem_erase (ex i).property)
    _ (Finset.mem_of_mem_erase (ex j).property)]
  fin_cases i <;> fin_cases j <;> simp [corrNoXRel,ax,ex,enumerationEquiv_val,hyz,hyw,hzw,
    Ne.symm hxy,Ne.symm hxz,Ne.symm hxw,Ne.symm hyz,Ne.symm hyw,Ne.symm hzw]

theorem coreCountNoY {s B : Finset α} {x y z w : α} (h : FourWithIsolates s B x y z w) :
    numLE (s.erase y) = 2 := by
  rcases h with ⟨hs,hc,hr,hB,hsep,hanti⟩
  obtain ⟨hxy,hxz,hxw,hyz,hyw,hzw⟩ := distinctFour hs hc
  have hmem (a : α) : a∈s ↔ a=x ∨ a=y ∨ a=z ∨ a=w := by simp [hs]
  have hY : s.erase y = {x,z,w} := by
    ext a
    simp only [Finset.mem_erase,hmem,Finset.mem_insert,Finset.mem_singleton]
    aesop
  let ay : Fin 3 → α := ![x,z,w]
  have hay : s.erase y = Finset.univ.image ay := by
    rw [hY]
    ext a
    simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro (rfl|rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp [ay]
  have hyinj : Function.Injective ay := by
    intro i j e
    fin_cases i <;> fin_cases j <;> simp_all [ay]
  let ey := enumerationEquiv ay hay hyinj
  rw [count_pattern ey corrNoYRel, corrNoY_count]
  intro i j
  rw [hr _ (Finset.mem_of_mem_erase (ey i).property)
    _ (Finset.mem_of_mem_erase (ey j).property)]
  fin_cases i <;> fin_cases j <;> simp [corrNoYRel,ay,ey,enumerationEquiv_val,hxy,hxz,hxw,hzw,
   Ne.symm hxz,Ne.symm hxw,Ne.symm hyz,Ne.symm hyw,Ne.symm hzw]

theorem coreCountBoth {s B : Finset α} {x y z w : α} (h : FourWithIsolates s B x y z w) :
    numLE (sQ s x y) = 1 := by
  rcases h with ⟨hs,hc,hr,hB,hsep,hanti⟩
  obtain ⟨hxy,hxz,hxw,hyz,hyw,hzw⟩ := distinctFour hs hc
  have hmem (a : α) : a∈s ↔ a=x ∨ a=y ∨ a=z ∨ a=w := by simp [hs]
  have hX : s.erase x = {y,z,w} := by
    ext a
    simp only [Finset.mem_erase,hmem,Finset.mem_insert,Finset.mem_singleton]
    aesop
  have hXY : sQ s x y = {z,w} := by
    unfold sQ
    rw [hX]
    ext a
    simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
    aesop
  let axy : Fin 2 → α := ![z,w]
  have haxy : sQ s x y = Finset.univ.image axy := by
    rw [hXY]
    ext a
    simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro (rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp [axy]
  have hxyinj : Function.Injective axy := by
    intro i j e
    fin_cases i <;> fin_cases j <;> simp_all [axy]
  let exy := enumerationEquiv axy haxy hxyinj
  rw [count_pattern exy corrBothRel, corrBoth_count]
  intro i j
  rw [hr _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (exy i).property))
    _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (exy j).property))]
  fin_cases i <;> fin_cases j <;> simp [corrBothRel,axy,exy,enumerationEquiv_val,hzw,
   Ne.symm hxz,Ne.symm hxw,Ne.symm hyz,Ne.symm hyw,Ne.symm hzw]

theorem coreCounts {s B : Finset α} {x y z w : α} (h : FourWithIsolates s B x y z w) :
    numLE s = 5 ∧ numLE (s.erase x) = 2 ∧ numLE (s.erase y) = 2 ∧
      numLE (sQ s x y) = 1 := by
  exact ⟨coreCountFour h,coreCountNoX h,coreCountNoY h,coreCountBoth h⟩

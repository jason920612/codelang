intent Available(box:Parcel) -> 0..50 @Pieces {
    uses [];
    ensures result==(box.label=="" ? 0 : box.units);
}
fn available implements Available {
    return [box.label,box.units] = box.label=="" ? 0 : box.units;
}

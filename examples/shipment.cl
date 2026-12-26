// Pass the parcel and the writable shelf to the receiving desk.
// Only the front bin can change. The back bin stays untouched.
intent Unload(job:Shipment) -> 0..50 @Pieces {
    uses [Receive];
    requires job.target.stock[Bin.Front]<=50;
    updates job.target.stock[Bin.Front] = job.target.stock[Bin.Front]+
        (job.cargo.box.label=="" ? 0 : job.cargo.box.units);
    ensures result==(job.cargo.box.label=="" ? 0 : job.cargo.box.units);
}
proc unload implements Unload {
    [receive,job.cargo.box.label,job.cargo.box.units,job.target.stock]
        return receive(Parcel{job.cargo.box},Shelf{job.target});
}
